//! The proof tree's structure: its leaf cut, its merged leaves in integers, and the tree above
//! the cut (zk-STARK.md §6.8).
//!
//! A tensor's legs follow one rule everywhere. A leaf's are [`Network::leaf_legs`] less the
//! sliced edges. A join of `A` (left) and `B` (right) sums the legs they share, `S`, taken in
//! `A`'s order, and keeps `A`'s other legs then `B`'s: `legs(C) = (A − S) ++ (B − S)`.
//!
//! Above the cut, merged leaves are numbered first, in the order the tree's nodes name them
//! (node by node, left operand before right), then the joins above the cut, in node order. The
//! root is the last join.

use crate::net::{restrict, Network};
use crate::wire::{Operand, ProofTree};
use crate::Error;

/// Most legs of a tensor inside a merged leaf.
pub const K: usize = 16;
/// Bits a rounded merged leaf keeps.
pub const B: u32 = 24;
/// Mantissa bits a join inside a merged leaf keeps.
pub const JOIN_BITS: u32 = 44;

/// A child of a join above the cut: a merged leaf or an earlier join, in the numbering above.
pub type Id = usize;

/// The structure of one slice's proof tree (the same for every slice of a task).
#[derive(Clone, Debug)]
pub struct Plan {
    /// The operand each merged leaf stands for.
    pub merged: Vec<Operand>,
    /// Legs of every id: the merged leaves, then the joins.
    pub legs: Vec<Vec<u32>>,
    /// Whether each merged leaf is rounded.
    pub rounded: Vec<bool>,
    /// Children of each join above the cut; join `k` is id `merged.len() + k`.
    pub joins: Vec<(Id, Id)>,
    /// Σ 2^|legs(A) ∪ legs(B)| over the joins inside the merged leaves.
    pub leaf_flops: f64,
    /// The sliced edges, in tree order.
    pub sliced: Vec<u32>,
    nodes: Vec<(Operand, Operand)>,
    node_legs: Vec<Vec<u32>>,
}

/// Shared legs (in `a`'s order), `a`'s others, `b`'s others.
pub fn split(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>, Vec<u32>) {
    let s: Vec<u32> = a.iter().copied().filter(|l| b.contains(l)).collect();
    let fa = a.iter().copied().filter(|l| !s.contains(l)).collect();
    let fb = b.iter().copied().filter(|l| !s.contains(l)).collect();
    (s, fa, fb)
}

fn union_len(a: &[u32], b: &[u32]) -> usize {
    a.len() + b.iter().filter(|l| !a.contains(l)).count()
}

impl Plan {
    pub fn new(net: &Network, tree: &ProofTree) -> Result<Self, Error> {
        Self::with_k(net, tree, K)
    }

    /// [`Self::new`] with another bound on a merged leaf's tensors (for tests on small
    /// circuits).
    pub(crate) fn with_k(net: &Network, tree: &ProofTree, k: usize) -> Result<Self, Error> {
        let sliced = tree.sliced.clone();
        // Each sliced edge must join two leaves of the tree, and not leave ket0 or enter bra0.
        for &e in &sliced {
            if (e as usize) < net.qubits || net.bra.contains(&e) {
                return Err(Error::Invalid(format!(
                    "edge {e} of a ket0 or bra0 is sliced"
                )));
            }
        }
        let mut leaf_seen = std::collections::BTreeSet::new();
        let mut node_used = vec![false; tree.nodes.len()];
        let mut edge_count = std::collections::BTreeMap::<u32, u32>::new();
        let mut node_legs: Vec<Vec<u32>> = Vec::with_capacity(tree.nodes.len());
        let mut unit = Vec::with_capacity(tree.nodes.len());
        let mut nodes = Vec::with_capacity(tree.nodes.len());
        let operand = |op: Operand,
                       i: usize,
                       node_legs: &Vec<Vec<u32>>,
                       unit: &Vec<bool>,
                       leaf_seen: &mut std::collections::BTreeSet<Operand>,
                       node_used: &mut Vec<bool>,
                       edge_count: &mut std::collections::BTreeMap<u32, u32>|
         -> Result<(Vec<u32>, bool), Error> {
            match op {
                Operand::Node(j) => {
                    let j = j as usize;
                    if j >= i {
                        return Err(Error::Invalid(format!("node {i} names a later node {j}")));
                    }
                    if std::mem::replace(&mut node_used[j], true) {
                        return Err(Error::Invalid(format!("node {j} is used twice")));
                    }
                    Ok((node_legs[j].clone(), unit[j]))
                }
                leaf => {
                    if !leaf_seen.insert(leaf) {
                        return Err(Error::Invalid(format!("leaf {leaf:?} is used twice")));
                    }
                    let legs = net.leaf_legs(leaf)?;
                    for &l in &legs {
                        *edge_count.entry(l).or_default() += 1;
                    }
                    if legs.iter().filter(|l| !sliced.contains(l)).count() > k {
                        return Err(Error::Invalid(format!(
                            "leaf {leaf:?} has more than {k} legs"
                        )));
                    }
                    let u = match leaf {
                        Operand::Gate(g) => net.gates[g as usize].is_unit_monomial(),
                        _ => true,
                    };
                    Ok((
                        legs.into_iter().filter(|l| !sliced.contains(l)).collect(),
                        u,
                    ))
                }
            }
        };
        for (i, n) in tree.nodes.iter().enumerate() {
            let (la, ua) = operand(
                n.left,
                i,
                &node_legs,
                &unit,
                &mut leaf_seen,
                &mut node_used,
                &mut edge_count,
            )?;
            let (lb, ub) = operand(
                n.right,
                i,
                &node_legs,
                &unit,
                &mut leaf_seen,
                &mut node_used,
                &mut edge_count,
            )?;
            let (_, fa, fb) = split(&la, &lb);
            node_legs.push(fa.into_iter().chain(fb).collect());
            unit.push(ua && ub);
            nodes.push((n.left, n.right));
        }
        let root = tree.nodes.len() - 1;
        if node_used[..root].iter().any(|u| !u) {
            return Err(Error::Invalid("a node is not used".into()));
        }
        if !node_legs[root].is_empty() {
            return Err(Error::Invalid("the root has open legs".into()));
        }
        if edge_count.values().any(|&c| c != 2) {
            return Err(Error::Invalid("an edge does not join two leaves".into()));
        }
        // The tree is over every leaf of the network: a dropped component closes on its own
        // and would pass the checks above.
        if let Some(e) = (0..net.wire_edges).find(|e| !edge_count.contains_key(e)) {
            return Err(Error::Invalid(format!("wire edge {e} is not in the tree")));
        }
        if let Some(e) = sliced.iter().find(|e| !edge_count.contains_key(e)) {
            return Err(Error::Invalid(format!(
                "sliced edge {e} is not in the tree"
            )));
        }
        // ok: the subtree has at most K legs on every tensor.
        let leaf_ok = |op: Operand| -> Result<bool, Error> {
            Ok(net
                .leaf_legs(op)?
                .iter()
                .filter(|l| !sliced.contains(l))
                .count()
                <= k)
        };
        let mut ok = vec![false; nodes.len()];
        let mut leaf_flops = 0.0;
        let op_ok = |op: Operand, ok: &Vec<bool>| -> Result<bool, Error> {
            match op {
                Operand::Node(j) => Ok(ok[j as usize]),
                leaf => leaf_ok(leaf),
            }
        };
        let op_legs = |op: Operand| -> Result<Vec<u32>, Error> {
            match op {
                Operand::Node(j) => Ok(node_legs[j as usize].clone()),
                leaf => Ok(net
                    .leaf_legs(leaf)?
                    .into_iter()
                    .filter(|l| !sliced.contains(l))
                    .collect()),
            }
        };
        for (i, &(a, b)) in nodes.iter().enumerate() {
            ok[i] = node_legs[i].len() <= k && op_ok(a, &ok)? && op_ok(b, &ok)?;
            if ok[i] {
                leaf_flops += (union_len(&op_legs(a)?, &op_legs(b)?) as f64).exp2();
            }
        }
        if ok[root] {
            return Err(Error::Invalid("the whole tree is one merged leaf".into()));
        }
        // Merged leaves: the ok operands of joins above the cut, in node order, left first.
        let mut merged = Vec::new();
        let mut id_of_node = vec![usize::MAX; nodes.len()];
        let mut leaf_id = std::collections::BTreeMap::<Operand, usize>::new();
        for (i, &(a, b)) in nodes.iter().enumerate() {
            if ok[i] {
                continue;
            }
            for op in [a, b] {
                if op_ok(op, &ok)? {
                    leaf_id.insert(op, merged.len());
                    merged.push(op);
                }
            }
        }
        let mut legs: Vec<Vec<u32>> = merged
            .iter()
            .map(|&op| op_legs(op))
            .collect::<Result<_, _>>()?;
        let rounded = merged
            .iter()
            .map(|&op| match op {
                Operand::Node(j) => !unit[j as usize],
                Operand::Gate(g) => !net.gates[g as usize].is_unit_monomial(),
                _ => false,
            })
            .collect();
        let mut joins = Vec::new();
        for (i, &(a, b)) in nodes.iter().enumerate() {
            if ok[i] {
                continue;
            }
            let child = |op: Operand| match op {
                Operand::Node(j) if !ok[j as usize] => id_of_node[j as usize],
                op => leaf_id[&op],
            };
            joins.push((child(a), child(b)));
            id_of_node[i] = legs.len();
            legs.push(node_legs[i].clone());
        }
        Ok(Self {
            merged,
            legs,
            rounded,
            joins,
            leaf_flops,
            sliced,
            nodes,
            node_legs,
        })
    }

    pub fn leaves(&self) -> usize {
        self.merged.len()
    }

    /// R: the rounded merged leaves.
    pub fn rounded_count(&self) -> usize {
        self.rounded.iter().filter(|&&r| r).count()
    }

    /// L: the legs of all merged leaves.
    pub fn leaf_legs(&self) -> usize {
        self.legs[..self.leaves()].iter().map(|l| l.len()).sum()
    }

    /// Σ |S| over the joins above the cut: one sumcheck round each.
    pub fn rounds(&self) -> usize {
        self.joins
            .iter()
            .map(|&(a, b)| split(&self.legs[a], &self.legs[b]).0.len())
            .sum()
    }

    /// `(T, F)` of one pass above the cut: entries read and written, and multiply-adds.
    pub fn above_cost(&self) -> (f64, f64) {
        let mut t = 0.0;
        let mut f = 0.0;
        for (k, &(a, b)) in self.joins.iter().enumerate() {
            let c = self.leaves() + k;
            t += (self.legs[a].len() as f64).exp2()
                + (self.legs[b].len() as f64).exp2()
                + (self.legs[c].len() as f64).exp2();
            f += (union_len(&self.legs[a], &self.legs[b]) as f64).exp2();
        }
        (t, f)
    }

    /// Bytes a prover holds for one chain: every tensor's residues as 4 bytes, plus the
    /// merged leaves' integers (16 bytes an entry).
    pub fn stored_bytes(&self) -> f64 {
        let all: f64 = self.legs.iter().map(|l| (l.len() as f64).exp2()).sum();
        let leaves: f64 = self.legs[..self.leaves()]
            .iter()
            .map(|l| (l.len() as f64).exp2())
            .sum();
        4.0 * all + 16.0 * leaves
    }

    /// Peak bytes of a prover's chain: [`Self::stored_bytes`] plus the largest join's
    /// transient f64 copies of its children and result, and its two eq tables.
    pub fn peak_bytes(&self) -> f64 {
        let transient = self
            .joins
            .iter()
            .enumerate()
            .map(|(k, &(a, b))| {
                let (_, fa, fb) = split(&self.legs[a], &self.legs[b]);
                let n = |l: usize| (l as f64).exp2();
                let c = self.leaves() + k;
                8.0 * (n(self.legs[a].len()) + n(self.legs[b].len()) + n(self.legs[c].len()))
                    + 40.0 * (n(fa.len()) + n(fb.len()))
            })
            .fold(0.0, f64::max);
        self.stored_bytes() + transient
    }

    /// The merged leaves of one slice, in integers; `values[i]` is sliced edge `sliced[i]`.
    pub fn merged_leaves(&self, net: &Network, values: &[u8]) -> Result<Vec<IntLeaf>, Error> {
        if values.len() != self.sliced.len() || values.iter().any(|&v| v > 1) {
            return Err(Error::Invalid(
                "slice values do not match the sliced edges".into(),
            ));
        }
        let fixed: Vec<(u32, u8)> = self
            .sliced
            .iter()
            .copied()
            .zip(values.iter().copied())
            .collect();
        self.merged
            .iter()
            .zip(&self.rounded)
            .map(|(&op, &rounded)| {
                let t = self.build(net, op, &fixed)?;
                Ok(if rounded { t.round(B) } else { t.exact()? })
            })
            .collect()
    }

    fn build(&self, net: &Network, op: Operand, fixed: &[(u32, u8)]) -> Result<ITensor, Error> {
        match op {
            Operand::Node(j) => {
                let (a, b) = self.nodes[j as usize];
                let ta = self.build(net, a, fixed)?;
                let tb = self.build(net, b, fixed)?;
                let c = ta.join(&tb);
                debug_assert_eq!(c.legs, self.node_legs[j as usize]);
                Ok(c)
            }
            leaf => {
                let v = net.leaf_values(leaf)?;
                let (legs, re) = restrict(&v.legs, &v.re, fixed);
                let (_, im) = restrict(&v.legs, &v.im, fixed);
                Ok(ITensor {
                    legs,
                    re: re.into_iter().map(i128::from).collect(),
                    im: im.into_iter().map(i128::from).collect(),
                    exp: v.exp,
                })
            }
        }
    }
}

/// `(T, F)` of one slice's pass of the whole tree, as the quorum contracts it: entries read
/// and written, and multiply-adds, with the sliced edges fixed.
pub fn pass_cost(net: &Network, tree: &ProofTree) -> Result<(f64, f64), Error> {
    let mut node_legs: Vec<Vec<u32>> = Vec::with_capacity(tree.nodes.len());
    let (mut t, mut f) = (0.0, 0.0);
    for (i, n) in tree.nodes.iter().enumerate() {
        let [a, b] = [n.left, n.right].map(|op| -> Result<Vec<u32>, Error> {
            match op {
                Operand::Node(j) if (j as usize) < i => Ok(node_legs[j as usize].clone()),
                Operand::Node(j) => Err(Error::Invalid(format!("node {i} names a later node {j}"))),
                leaf => Ok(net
                    .leaf_legs(leaf)?
                    .into_iter()
                    .filter(|l| !tree.sliced.contains(l))
                    .collect()),
            }
        });
        let (a, b) = (a?, b?);
        let (_, fa, fb) = split(&a, &b);
        let c: Vec<u32> = fa.into_iter().chain(fb).collect();
        t += (a.len() as f64).exp2() + (b.len() as f64).exp2() + (c.len() as f64).exp2();
        f += (union_len(&a, &b) as f64).exp2();
        node_legs.push(c);
    }
    Ok((t, f))
}

/// A tensor in integers: `(re + i·im) · 2^exp`.
#[derive(Clone, Debug)]
struct ITensor {
    legs: Vec<u32>,
    re: Vec<i128>,
    im: Vec<i128>,
    exp: i32,
}

/// A merged leaf of one slice: Gaussian integers on its legs, and its scale `s` (0 when not
/// rounded), so it stands for `(re + i·im) · 2^-(B + s)` when rounded, `re + i·im` when not.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntLeaf {
    pub legs: Vec<u32>,
    pub re: Vec<i64>,
    pub im: Vec<i64>,
    pub rounded: bool,
    pub scale: i64,
}

impl IntLeaf {
    /// `⌈log2 max(|re| + |im|)⌉`, as the bit length of `max(v, 1) − 1`.
    pub fn bound_bits(&self) -> u32 {
        let v = self
            .re
            .iter()
            .zip(&self.im)
            .map(|(&a, &b)| a.unsigned_abs() + b.unsigned_abs())
            .max()
            .unwrap_or(0)
            .max(1);
        64 - (v - 1).leading_zeros()
    }
}

fn bit_len(v: u128) -> u32 {
    128 - v.leading_zeros()
}

/// `x / 2^d` rounded half to even.
fn shr_even(x: i128, d: u32) -> i128 {
    if d == 0 {
        return x;
    }
    if d >= 127 {
        return 0;
    }
    let q = x >> d;
    let r = x - (q << d);
    let half = 1i128 << (d - 1);
    if r > half || (r == half && q & 1 == 1) {
        q + 1
    } else {
        q
    }
}

impl ITensor {
    fn max_bits(&self) -> u32 {
        self.re
            .iter()
            .chain(&self.im)
            .map(|v| bit_len(v.unsigned_abs()))
            .max()
            .unwrap_or(0)
    }

    fn shift(&mut self, d: u32) {
        for v in self.re.iter_mut().chain(self.im.iter_mut()) {
            *v = shr_even(*v, d);
        }
        self.exp += d as i32;
    }

    /// The exact contraction over the shared legs, then right shifts of one bit, each
    /// rounding half to even, until the largest component has at most 44 bits.
    fn join(&self, other: &ITensor) -> ITensor {
        let (s, fa, fb) = split(&self.legs, &other.legs);
        let pos = |legs: &[u32], l: u32| legs.iter().position(|&x| x == l).unwrap();
        let offsets = |legs: &[u32], sub: &[u32]| -> Vec<usize> {
            (0..1usize << sub.len())
                .map(|i| {
                    sub.iter()
                        .enumerate()
                        .map(|(j, &l)| ((i >> j) & 1) << pos(legs, l))
                        .sum()
                })
                .collect()
        };
        let (a_fa, a_s) = (offsets(&self.legs, &fa), offsets(&self.legs, &s));
        let (b_fb, b_s) = (offsets(&other.legs, &fb), offsets(&other.legs, &s));
        let nfa = a_fa.len();
        let n = nfa * b_fb.len();
        let mut re = vec![0i128; n];
        let mut im = vec![0i128; n];
        for (j, &ob) in b_fb.iter().enumerate() {
            for (i, &oa) in a_fa.iter().enumerate() {
                let (mut sr, mut si) = (0i128, 0i128);
                for (&sa, &sb) in a_s.iter().zip(&b_s) {
                    let (ar, ai) = (self.re[oa | sa], self.im[oa | sa]);
                    let (br, bi) = (other.re[ob | sb], other.im[ob | sb]);
                    sr += ar * br - ai * bi;
                    si += ar * bi + ai * br;
                }
                re[i + j * nfa] = sr;
                im[i + j * nfa] = si;
            }
        }
        let mut c = ITensor {
            legs: fa.into_iter().chain(fb).collect(),
            re,
            im,
            exp: self.exp + other.exp,
        };
        // One bit at a time, as §6.8 states: repeated half-even shifts differ from one shift
        // by the whole amount.
        while c.max_bits() > JOIN_BITS {
            c.shift(1);
        }
        c
    }

    /// A rounded leaf: scale `s = −(β + exp)` puts its largest component in [1/2, 1); the
    /// entries are then rounded, half to even, to the `2^-(b + s)` grid. All zero: `s = 0`.
    fn round(&self, b: u32) -> IntLeaf {
        let beta = self.max_bits();
        let (re, im, scale) = if beta == 0 {
            (vec![0; self.re.len()], vec![0; self.im.len()], 0)
        } else {
            let scale = -(beta as i64 + self.exp as i64);
            let q = |v: i128| -> i64 {
                if beta > b {
                    shr_even(v, beta - b) as i64
                } else {
                    (v << (b - beta)) as i64
                }
            };
            (
                self.re.iter().map(|&v| q(v)).collect(),
                self.im.iter().map(|&v| q(v)).collect(),
                scale,
            )
        };
        IntLeaf {
            legs: self.legs.clone(),
            re,
            im,
            rounded: true,
            scale,
        }
    }

    /// An unrounded leaf: its value, exactly, as integers in {0, ±1}.
    fn exact(&self) -> Result<IntLeaf, Error> {
        let to_int = |v: i128| -> Option<i64> {
            let x = if self.exp >= 0 {
                v.checked_shl(self.exp as u32)?
            } else {
                let d = (-self.exp) as u32;
                if d < 127 && v & ((1i128 << d) - 1) != 0 {
                    return None;
                }
                if d >= 127 {
                    0
                } else {
                    v >> d
                }
            };
            (x.abs() <= 1).then_some(x as i64)
        };
        let conv = |vs: &[i128]| -> Option<Vec<i64>> { vs.iter().map(|&v| to_int(v)).collect() };
        match (conv(&self.re), conv(&self.im)) {
            (Some(re), Some(im)) => Ok(IntLeaf {
                legs: self.legs.clone(),
                re,
                im,
                rounded: false,
                scale: 0,
            }),
            _ => Err(Error::Invalid(
                "an unrounded leaf is not in {0, ±1, ±i}".into(),
            )),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn half_even_shifts() {
        assert_eq!(shr_even(5, 1), 2);
        assert_eq!(shr_even(7, 1), 4);
        assert_eq!(shr_even(-5, 1), -2);
        assert_eq!(shr_even(-7, 1), -4);
        assert_eq!(shr_even(6, 2), 2);
        assert_eq!(shr_even(10, 2), 2);
        assert_eq!(shr_even(-10, 2), -2);
    }

    #[test]
    fn a_join_shifts_one_bit_at_a_time() {
        let scalar = |re: i128| ITensor {
            legs: vec![],
            re: vec![re],
            im: vec![0],
            exp: 0,
        };
        // −(2^46 + 4997) has 47 bits: three single shifts, which one shift by 3 would not match.
        let c = scalar(-(1i128 << 46) - 4997).join(&scalar(1));
        assert_eq!(c.re, vec![-8796093022832]);
        assert_eq!(shr_even(-(1i128 << 46) - 4997, 3), -8796093022833);
        assert_eq!(c.exp, 3);
    }

    #[test]
    fn bound_bits_is_a_ceiling() {
        let leaf = |v: i64| IntLeaf {
            legs: vec![],
            re: vec![v],
            im: vec![0],
            rounded: true,
            scale: 0,
        };
        assert_eq!(leaf(0).bound_bits(), 0);
        assert_eq!(leaf(1).bound_bits(), 0);
        assert_eq!(leaf(2).bound_bits(), 1);
        assert_eq!(leaf(3).bound_bits(), 2);
        assert_eq!(leaf(1 << 24).bound_bits(), 24);
        assert_eq!(leaf((1 << 24) + 1).bound_bits(), 25);
    }
}
