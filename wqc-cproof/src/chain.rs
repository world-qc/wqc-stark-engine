//! One chain: one prime under one map (zk-STARK.md §6.8).
//!
//! The prover contracts the tree above the cut over `F_p`, keeping every tensor, and claims
//! the root. Each join `C = A · B` with shared legs `S` reduces the claim `C~(r)` by a
//! sumcheck over `S` of `A~(r_A, s) · B~(s, r_B)`, one round per shared leg in `S`'s order,
//! and leaves one claim on each child. A merged leaf's claim is checked against the leaf.

use crate::field::{Field, E, X};
use crate::tree::{split, Plan};

/// The Fiat–Shamir transcript: blake3 in derive-key mode with context `WQC_CPROOF_V1`.
pub struct Transcript(blake3::Hasher);

impl Transcript {
    /// Starts a chain's transcript with its dispatch context.
    pub fn new(
        task_id: &[u8],
        slice_id: &[u8],
        tree_hash: &[u8; 32],
        m: u16,
        j: u16,
        map: u8,
    ) -> Self {
        let mut h = blake3::Hasher::new_derive_key("WQC_CPROOF_V1");
        h.update(&(task_id.len() as u32).to_le_bytes());
        h.update(task_id);
        h.update(&(slice_id.len() as u32).to_le_bytes());
        h.update(slice_id);
        h.update(tree_hash);
        h.update(&m.to_le_bytes());
        h.update(&j.to_le_bytes());
        h.update(&[map]);
        Transcript(h)
    }

    pub fn absorb_u32(&mut self, v: u32) {
        self.0.update(&v.to_le_bytes());
    }

    pub fn absorb(&mut self, x: &X) {
        for v in x {
            self.0.update(&(*v as u32).to_le_bytes());
        }
    }

    /// The next 40 bytes of output, as five u64 LE reduced mod p; those bytes are absorbed.
    pub fn challenge(&mut self, f: &Field) -> X {
        let mut out = [0u8; 40];
        self.0.finalize_xof().fill(&mut out);
        self.0.update(&out);
        std::array::from_fn(|i| u64::from_le_bytes(out[8 * i..8 * i + 8].try_into().unwrap()) % f.p)
    }
}

/// A chain's messages: the root, then per join (from the root down) `g0, g2` per round and the
/// children's values `a, b`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Chain {
    pub root: u64,
    pub msgs: Vec<X>,
}

/// Reorders `data` from `from` (bit k ↔ leg k) to `to`, by two lookup tables.
pub fn permute<T: Copy + Default>(data: &[T], from: &[u32], to: &[u32]) -> Vec<T> {
    let n = to.len();
    // new bit j is old bit pos[j]
    let pos: Vec<usize> = to
        .iter()
        .map(|l| from.iter().position(|x| x == l).unwrap())
        .collect();
    let lo_bits = n.min(12);
    let lo: Vec<usize> = (0..1usize << lo_bits)
        .map(|i| (0..lo_bits).map(|j| ((i >> j) & 1) << pos[j]).sum())
        .collect();
    let hi: Vec<usize> = (0..1usize << (n - lo_bits))
        .map(|i| {
            (0..n - lo_bits)
                .map(|j| ((i >> j) & 1) << pos[lo_bits + j])
                .sum()
        })
        .collect();
    let mut out = vec![T::default(); 1 << n];
    let mask = (1usize << lo_bits) - 1;
    for (i, o) in out.iter_mut().enumerate() {
        *o = data[lo[i & mask] | hi[i >> lo_bits]];
    }
    out
}

/// The residues of a merged leaf under `i ↦ σ`.
pub fn leaf_residues(f: &Field, sigma: u64, re: &[i64], im: &[i64]) -> Vec<f64> {
    let p = f.p as i64;
    re.iter()
        .zip(im)
        .map(|(&a, &b)| {
            let (a, b) = (a.rem_euclid(p) as u64, b.rem_euclid(p) as u64);
            ((a + b * sigma % f.p) % f.p) as f64
        })
        .collect()
}

/// The forward pass: every tensor's residues (as f32, exact below 2^24) and the layout each is
/// stored in. A child is stored in the order its parent's join reads it.
pub fn forward(f: &Field, plan: &Plan, leaves: Vec<Vec<f64>>) -> (Vec<Vec<f32>>, Vec<Vec<u32>>) {
    let nl = plan.leaves();
    let mut layouts: Vec<Vec<u32>> = plan.legs.clone();
    let mut vals: Vec<Vec<f32>> = leaves
        .into_iter()
        .map(|v| v.into_iter().map(|x| x as f32).collect())
        .collect();
    let mut part = Vec::new();
    for (k, &(a, b)) in plan.joins.iter().enumerate() {
        let (s, fa, fb) = split(&plan.legs[a], &plan.legs[b]);
        let ta: Vec<u32> = fa.iter().chain(&s).copied().collect();
        let tb: Vec<u32> = s.iter().chain(&fb).copied().collect();
        if layouts[a] != ta {
            vals[a] = permute(&vals[a], &layouts[a], &ta);
            layouts[a] = ta;
        }
        if layouts[b] != tb {
            vals[b] = permute(&vals[b], &layouts[b], &tb);
            layouts[b] = tb;
        }
        let (nfa, ns, nfb) = (1usize << fa.len(), 1usize << s.len(), 1usize << fb.len());
        let am: Vec<f64> = vals[a].iter().map(|&v| v as f64).collect();
        let bm: Vec<f64> = vals[b].iter().map(|&v| v as f64).collect();
        let mut c = vec![0.0f64; nfa * nfb];
        f.gemm(
            nfa,
            nfb,
            ns,
            &am,
            1,
            nfa as isize,
            &bm,
            ns,
            &mut c,
            &mut part,
        );
        drop((am, bm));
        debug_assert_eq!(nl + k, vals.len());
        vals.push(c.into_iter().map(|v| v as f32).collect());
    }
    (vals, layouts)
}

fn child_point(legs: &[u32], s: &[u32], fa: &[u32], fb: &[u32], r: &[X], rho: &[X]) -> Vec<X> {
    legs.iter()
        .map(|l| {
            if let Some(i) = fa.iter().position(|x| x == l) {
                r[i]
            } else if let Some(i) = fb.iter().position(|x| x == l) {
                r[fa.len() + i]
            } else {
                rho[s.iter().position(|x| x == l).unwrap()]
            }
        })
        .collect()
}

fn to_x(v: &[f64], n: usize) -> Vec<X> {
    (0..n)
        .map(|i| std::array::from_fn(|c| v[c * n + i] as u64))
        .collect()
}

/// Proves one chain from the forward pass's tensors.
pub fn prove(
    f: &Field,
    plan: &Plan,
    vals: &[Vec<f32>],
    layouts: &[Vec<u32>],
    tr: &mut Transcript,
) -> Chain {
    let nl = plan.leaves();
    let root_id = plan.legs.len() - 1;
    let root = vals[root_id][0] as u64;
    tr.absorb_u32(root as u32);
    let mut points: Vec<Option<Vec<X>>> = vec![None; plan.legs.len()];
    points[root_id] = Some(vec![]);
    let mut msgs = Vec::new();
    let mut part = Vec::new();
    let (mut ea, mut eb) = (Vec::new(), Vec::new());
    for k in (0..plan.joins.len()).rev() {
        let c = nl + k;
        let (a, b) = plan.joins[k];
        let r = points[c].take().expect("a claim on every join");
        let (s, fa, fb) = split(&plan.legs[a], &plan.legs[b]);
        let ta: Vec<u32> = fa.iter().chain(&s).copied().collect();
        let tb: Vec<u32> = s.iter().chain(&fb).copied().collect();
        let am: Vec<f64> = if layouts[a] == ta {
            vals[a].iter().map(|&v| v as f64).collect()
        } else {
            permute(&vals[a], &layouts[a], &ta)
                .into_iter()
                .map(|v| v as f64)
                .collect()
        };
        let bm: Vec<f64> = if layouts[b] == tb {
            vals[b].iter().map(|&v| v as f64).collect()
        } else {
            permute(&vals[b], &layouts[b], &tb)
                .into_iter()
                .map(|v| v as f64)
                .collect()
        };
        let (nfa, ns, nfb) = (1usize << fa.len(), 1usize << s.len(), 1usize << fb.len());
        f.eq_into(&r[..fa.len()], &mut ea);
        f.eq_into(&r[fa.len()..], &mut eb);
        // av[s] = Σ_fa ea[fa] · A[fa + s·nfa];  bv[s] = Σ_fb B[s + fb·ns] · eb[fb]
        let mut avs = vec![0.0; ns * E];
        f.gemm(
            ns,
            E,
            nfa,
            &am,
            nfa as isize,
            1,
            &ea,
            nfa,
            &mut avs,
            &mut part,
        );
        let mut bvs = vec![0.0; ns * E];
        f.gemm(
            ns,
            E,
            nfb,
            &bm,
            1,
            ns as isize,
            &eb,
            nfb,
            &mut bvs,
            &mut part,
        );
        drop((am, bm));
        let mut av = to_x(&avs, ns);
        let mut bv = to_x(&bvs, ns);
        let mut rho = Vec::with_capacity(s.len());
        for _ in 0..s.len() {
            let h = av.len() / 2;
            let (mut g0, mut g2) = ([0u64; E], [0u64; E]);
            for q in 0..h {
                let (a0, a1, b0, b1) = (av[2 * q], av[2 * q + 1], bv[2 * q], bv[2 * q + 1]);
                g0 = f.add(&g0, &f.mul(&a0, &b0));
                let a2 = f.sub(&f.add(&a1, &a1), &a0);
                let b2 = f.sub(&f.add(&b1, &b1), &b0);
                g2 = f.add(&g2, &f.mul(&a2, &b2));
            }
            msgs.push(g0);
            msgs.push(g2);
            tr.absorb(&g0);
            tr.absorb(&g2);
            let x = tr.challenge(f);
            rho.push(x);
            av = (0..h)
                .map(|q| f.add(&av[2 * q], &f.mul(&x, &f.sub(&av[2 * q + 1], &av[2 * q]))))
                .collect();
            bv = (0..h)
                .map(|q| f.add(&bv[2 * q], &f.mul(&x, &f.sub(&bv[2 * q + 1], &bv[2 * q]))))
                .collect();
        }
        let (va, vb) = (av[0], bv[0]);
        msgs.push(va);
        msgs.push(vb);
        tr.absorb(&va);
        tr.absorb(&vb);
        points[a] = Some(child_point(&plan.legs[a], &s, &fa, &fb, &r, &rho));
        points[b] = Some(child_point(&plan.legs[b], &s, &fa, &fb, &r, &rho));
    }
    Chain { root, msgs }
}

/// The multilinear extension of a leaf's residues at `r` (bit k ↔ coordinate k).
fn mle(f: &Field, data: &[f64], r: &[X]) -> X {
    let eq = f.eq_table(r);
    let n = data.len();
    std::array::from_fn(|c| {
        let mut acc = 0u64;
        for (i, &d) in data.iter().enumerate() {
            acc = (acc + d as u64 * eq[c * n + i] as u64) % f.p;
        }
        acc
    })
}

/// Checks one chain against the merged leaves' residues.
pub fn verify(
    f: &Field,
    plan: &Plan,
    leaves: &[Vec<f64>],
    chain: &Chain,
    tr: &mut Transcript,
) -> Result<(), String> {
    if chain.root >= f.p {
        return Err("root is not a residue".into());
    }
    if chain.msgs.iter().flatten().any(|&v| v >= f.p) {
        return Err("a message is not in the field".into());
    }
    let nl = plan.leaves();
    let root_id = plan.legs.len() - 1;
    tr.absorb_u32(chain.root as u32);
    let mut claims: Vec<Option<(Vec<X>, X)>> = vec![None; plan.legs.len()];
    claims[root_id] = Some((vec![], f.base(chain.root)));
    let mut m = chain.msgs.iter();
    for k in (0..plan.joins.len()).rev() {
        let c = nl + k;
        let (a, b) = plan.joins[k];
        let (r, v) = claims[c].take().expect("a claim on every join");
        let (s, fa, fb) = split(&plan.legs[a], &plan.legs[b]);
        let mut cur = v;
        let mut rho = Vec::with_capacity(s.len());
        for _ in 0..s.len() {
            let (g0, g2) = (*m.next().ok_or("short")?, *m.next().ok_or("short")?);
            let g1 = f.sub(&cur, &g0);
            tr.absorb(&g0);
            tr.absorb(&g2);
            let x = tr.challenge(f);
            rho.push(x);
            cur = f.quad_at(&g0, &g1, &g2, &x);
        }
        let (va, vb) = (*m.next().ok_or("short")?, *m.next().ok_or("short")?);
        tr.absorb(&va);
        tr.absorb(&vb);
        if f.mul(&va, &vb) != cur {
            return Err(format!("join {k}: final check"));
        }
        claims[a] = Some((child_point(&plan.legs[a], &s, &fa, &fb, &r, &rho), va));
        claims[b] = Some((child_point(&plan.legs[b], &s, &fa, &fb, &r, &rho), vb));
    }
    if m.next().is_some() {
        return Err("trailing messages".into());
    }
    for (i, leaf) in leaves.iter().enumerate() {
        let (r, v) = claims[i].take().expect("a claim on every leaf");
        if mle(f, leaf, &r) != v {
            return Err(format!("merged leaf {i} does not match"));
        }
    }
    Ok(())
}
