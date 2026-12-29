//! The network of `⟨0…0|U|0…0⟩` and its leaves, numbered as wqc-core numbers them
//! (`tn/network.rs`).
//!
//! Wire `w` starts at a `ket0(w)` leaf on edge `w`. Unitary gate `i` takes the current edge of
//! each of its wires and gives each a new edge, numbered next in wire order. Wire `w` ends at
//! a `bra0(w)` leaf. The bond of gate `i`, when the tree takes it as halves, is edge
//! `wire_edges + i`. MEASURE, RESET and IF have no leaf.
//!
//! A leaf's legs are its inputs then its outputs, in the gate's wire order; a half's are its
//! wire's input, output and the bond. A tensor's entry index has bit `k` for leg `k`.

use crate::wire::{Gate, Operand};
use crate::Error;

/// A gate entry is rounded to `M · 2^-GATE_BITS` (zk-STARK.md §6.8).
pub const GATE_BITS: i32 = 44;

pub struct Network {
    pub qubits: usize,
    pub gates: Vec<Gate>,
    /// Edge of `bra0(w)`.
    pub bra: Vec<u32>,
    /// Inputs then outputs of each unitary gate.
    pub gate_legs: Vec<Option<Vec<u32>>>,
    /// Edges on wires; bonds follow.
    pub wire_edges: u32,
}

/// A leaf's entries: integer mantissas `re`, `im` and one exponent, so it stands for
/// `(re + i·im) · 2^exp`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeafValues {
    pub legs: Vec<u32>,
    pub re: Vec<i64>,
    pub im: Vec<i64>,
    pub exp: i32,
    /// Every entry is 0, ±1 or ±i (a unit monomial gate, a half or a basis state).
    pub unit: bool,
}

impl Network {
    pub fn build(qubits: usize, gates: Vec<Gate>) -> Result<Self, Error> {
        let mut current: Vec<u32> = (0..qubits as u32).collect();
        let mut next = qubits as u32;
        let mut gate_legs = Vec::with_capacity(gates.len());
        for (index, gate) in gates.iter().enumerate() {
            let Some(wires) = gate.wires() else {
                gate_legs.push(None);
                continue;
            };
            let mut seen = vec![false; qubits];
            for &w in &wires {
                if w >= qubits {
                    return Err(Error::Invalid(format!(
                        "gate {index}: wire {w} of {qubits}"
                    )));
                }
                if seen[w] {
                    return Err(Error::Invalid(format!("gate {index} repeats wire {w}")));
                }
                seen[w] = true;
            }
            let mut legs: Vec<u32> = wires.iter().map(|&w| current[w]).collect();
            for &w in &wires {
                current[w] = next;
                legs.push(next);
                next = next
                    .checked_add(1)
                    .ok_or_else(|| Error::Invalid("too many edges".into()))?;
            }
            gate_legs.push(Some(legs));
        }
        u32::try_from(gates.len())
            .ok()
            .and_then(|c| next.checked_add(c))
            .ok_or_else(|| Error::Invalid("too many edges".into()))?;
        Ok(Self {
            qubits,
            gates,
            bra: current,
            gate_legs,
            wire_edges: next,
        })
    }

    /// The legs of a leaf operand.
    pub fn leaf_legs(&self, leaf: Operand) -> Result<Vec<u32>, Error> {
        match leaf {
            Operand::Ket0(w) => {
                let w = w as usize;
                if w >= self.qubits {
                    return Err(Error::Invalid(format!(
                        "ket0({w}) of {} wires",
                        self.qubits
                    )));
                }
                Ok(vec![w as u32])
            }
            Operand::Bra0(w) => self
                .bra
                .get(w as usize)
                .map(|&e| vec![e])
                .ok_or_else(|| Error::Invalid(format!("bra0({w}) of {} wires", self.qubits))),
            Operand::Gate(i) => self
                .gate_legs
                .get(i as usize)
                .and_then(|l| l.clone())
                .ok_or_else(|| Error::Invalid(format!("gate {i} is not a unitary gate"))),
            Operand::Control(i) | Operand::Target(i) => {
                let half = usize::from(matches!(leaf, Operand::Target(_)));
                match self.gates.get(i as usize) {
                    Some(Gate::CNOT(..) | Gate::CZ(..)) => {}
                    _ => return Err(Error::Invalid(format!("gate {i} has no halves"))),
                }
                let legs = self.gate_legs[i as usize].as_ref().expect("a unitary gate");
                Ok(vec![legs[half], legs[2 + half], self.wire_edges + i])
            }
            Operand::Node(_) => Err(Error::Invalid("a node is not a leaf".into())),
        }
    }

    /// A leaf's entries, before slicing.
    pub fn leaf_values(&self, leaf: Operand) -> Result<LeafValues, Error> {
        let legs = self.leaf_legs(leaf)?;
        let n = 1usize << legs.len();
        let (mut re, mut im) = (vec![0i64; n], vec![0i64; n]);
        let (exp, unit) = match leaf {
            Operand::Ket0(_) | Operand::Bra0(_) => {
                re[0] = 1;
                (0, true)
            }
            Operand::Control(_) => {
                // 1 where input, output and bond agree.
                re[0] = 1;
                re[0b111] = 1;
                (0, true)
            }
            Operand::Target(i) => {
                let cz = matches!(self.gates[i as usize], Gate::CZ(..));
                // Bond 0: identity. Bond 1: X (CNOT) or Z (CZ). Index = in | out<<1 | bond<<2.
                re[0b000] = 1;
                re[0b011] = 1;
                if cz {
                    re[0b100] = 1;
                    re[0b111] = -1;
                } else {
                    re[0b110] = 1;
                    re[0b101] = 1;
                }
                (0, true)
            }
            Operand::Gate(i) => {
                let gate = self.gates[i as usize];
                let k = gate.wires().expect("a unitary gate").len();
                for input in 0..1usize << k {
                    for (out, (vr, vi)) in column(&gate, input) {
                        let idx = input | out << k;
                        re[idx] = round_gate(vr);
                        im[idx] = round_gate(vi);
                    }
                }
                (-GATE_BITS, gate.is_unit_monomial())
            }
            Operand::Node(_) => unreachable!("leaf_legs refused it"),
        };
        Ok(LeafValues {
            legs,
            re,
            im,
            exp,
            unit,
        })
    }
}

/// `v · 2^44` rounded half to even (exact: a power of two scales an f64 exactly).
fn round_gate(v: f64) -> i64 {
    (v * (GATE_BITS as f64).exp2()).round_ties_even() as i64
}

/// The nonzero entries of column `input` of a gate's matrix: `(output, (re, im))`. Bit `j` of
/// an index is the gate's `j`-th wire. Values are wqc-core's (`tn/gates.rs`): rotation `sin`
/// and `cos` from `libm` (`V1_PORTABLE_MATH`).
fn column(gate: &Gate, input: usize) -> Vec<(usize, (f64, f64))> {
    let bit = |j: usize| (input >> j) & 1;
    let one = (1.0, 0.0);
    match *gate {
        Gate::H(_) => {
            let k = 1.0 / 2.0f64.sqrt();
            if input == 0 {
                vec![(0, (k, 0.0)), (1, (k, 0.0))]
            } else {
                vec![(0, (k, 0.0)), (1, (-k, 0.0))]
            }
        }
        Gate::X(_) => vec![(input ^ 1, one)],
        Gate::Y(_) => {
            // Y|0⟩ = i|1⟩, Y|1⟩ = −i|0⟩.
            if input == 0 {
                vec![(1, (0.0, 1.0))]
            } else {
                vec![(0, (0.0, -1.0))]
            }
        }
        Gate::Z(_) => vec![(input, if input == 0 { one } else { (-1.0, 0.0) })],
        Gate::S(_) => vec![(input, if input == 0 { one } else { (0.0, 1.0) })],
        Gate::T(_) => {
            let f = std::f64::consts::FRAC_1_SQRT_2;
            vec![(input, if input == 0 { one } else { (f, f) })]
        }
        Gate::RX(_, theta) => {
            let (s, c) = (libm::sin(theta / 2.0), libm::cos(theta / 2.0));
            vec![(input, (c, 0.0)), (input ^ 1, (0.0, -s))]
        }
        Gate::RY(_, theta) => {
            let (s, c) = (libm::sin(theta / 2.0), libm::cos(theta / 2.0));
            // [[c, −s], [s, c]]: column 0 is (c, s), column 1 is (−s, c).
            if input == 0 {
                vec![(0, (c, 0.0)), (1, (s, 0.0))]
            } else {
                vec![(0, (-s, 0.0)), (1, (c, 0.0))]
            }
        }
        Gate::RZ(_, theta) => {
            let (s, c) = (libm::sin(theta / 2.0), libm::cos(theta / 2.0));
            vec![(input, if input == 0 { (c, -s) } else { (c, s) })]
        }
        Gate::CNOT(..) => vec![(input ^ (bit(0) << 1), one)],
        Gate::CZ(..) => vec![(input, if input == 0b11 { (-1.0, 0.0) } else { one })],
        Gate::CCNOT(..) => vec![(input ^ ((bit(0) & bit(1)) << 2), one)],
        Gate::Other => unreachable!("not a unitary gate"),
    }
}

/// Keeps the entries where each fixed leg has its value, and drops those legs.
pub fn restrict<T: Copy>(legs: &[u32], data: &[T], fixed: &[(u32, u8)]) -> (Vec<u32>, Vec<T>) {
    let mut base = 0usize;
    let mut kept = Vec::new();
    for (k, l) in legs.iter().enumerate() {
        match fixed.iter().find(|(e, _)| e == l) {
            Some(&(_, v)) => base |= (v as usize) << k,
            None => kept.push(k),
        }
    }
    if kept.len() == legs.len() {
        return (legs.to_vec(), data.to_vec());
    }
    let out = (0..1usize << kept.len())
        .map(|i| {
            let mut idx = base;
            for (j, &k) in kept.iter().enumerate() {
                idx |= ((i >> j) & 1) << k;
            }
            data[idx]
        })
        .collect();
    (kept.iter().map(|&k| legs[k]).collect(), out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn edges_follow_wqc_core() {
        let net = Network::build(
            2,
            vec![Gate::H(0), Gate::CNOT(0, 1), Gate::Other, Gate::RZ(1, 0.3)],
        )
        .unwrap();
        assert_eq!(net.gate_legs[0], Some(vec![0, 2]));
        assert_eq!(net.gate_legs[1], Some(vec![2, 1, 3, 4]));
        assert_eq!(net.gate_legs[2], None);
        assert_eq!(net.gate_legs[3], Some(vec![4, 5]));
        assert_eq!(net.bra, vec![3, 5]);
        assert_eq!(net.wire_edges, 6);
        assert_eq!(net.leaf_legs(Operand::Target(1)).unwrap(), vec![1, 4, 7]);
    }

    #[test]
    fn halves_contract_to_their_gate() {
        for gate in [Gate::CNOT(0, 1), Gate::CZ(0, 1)] {
            let net = Network::build(2, vec![gate]).unwrap();
            let whole = net.leaf_values(Operand::Gate(0)).unwrap();
            let c = net.leaf_values(Operand::Control(0)).unwrap();
            let t = net.leaf_values(Operand::Target(0)).unwrap();
            // Gate legs [in_c, in_t, out_c, out_t]; halves [in, out, bond].
            for idx in 0..16usize {
                let (ic, it, oc, ot) = (idx & 1, idx >> 1 & 1, idx >> 2 & 1, idx >> 3 & 1);
                let sum: i64 = (0..2)
                    .map(|b| c.re[ic | oc << 1 | b << 2] * t.re[it | ot << 1 | b << 2])
                    .sum();
                assert_eq!(sum << GATE_BITS, whole.re[idx], "{gate:?} {idx:04b}");
            }
        }
    }

    #[test]
    fn restricting_drops_the_fixed_legs() {
        let (legs, data) = restrict(&[4, 7, 9], &[0, 1, 2, 3, 4, 5, 6, 7], &[(7, 1)]);
        assert_eq!(legs, vec![4, 9]);
        assert_eq!(data, vec![2, 3, 6, 7]);
    }
}
