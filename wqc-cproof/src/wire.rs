//! The circuit and the proof tree as the dispatch carries them.
//!
//! - Circuit: wqc-core's gate list, `[{"type":"H","params":0}, {"type":"CNOT","params":[0,1]},
//!   {"type":"RZ","params":[0,0.5]}, …]`. MEASURE, RESET and IF are read and skipped, as the
//!   network does, so gate indices stay those of the list.
//! - Proof tree: a network tree ([`ProofTree`]), the JSON of the dispatch's `contraction_tree`.
//!   Its hash is blake3 of its canonical encoding ([`ProofTree::canonical`]): keys in struct
//!   order, empty fields left out, no whitespace, as the orchestrator and the node encode it.

use serde::{Deserialize, Serialize};

use crate::Error;

/// A unitary gate of the circuit, or `Other` for MEASURE, RESET and IF.
#[derive(Clone, Copy, Debug, PartialEq)]
#[allow(clippy::upper_case_acronyms)]
pub enum Gate {
    H(usize),
    X(usize),
    Y(usize),
    Z(usize),
    T(usize),
    S(usize),
    CNOT(usize, usize),
    CZ(usize, usize),
    RX(usize, f64),
    RY(usize, f64),
    RZ(usize, f64),
    CCNOT(usize, usize, usize),
    Other,
}

impl Gate {
    /// The wires the gate acts on, in its operand order; `None` for `Other`.
    pub fn wires(&self) -> Option<Vec<usize>> {
        Some(match *self {
            Gate::H(t)
            | Gate::X(t)
            | Gate::Y(t)
            | Gate::Z(t)
            | Gate::T(t)
            | Gate::S(t)
            | Gate::RX(t, _)
            | Gate::RY(t, _)
            | Gate::RZ(t, _) => vec![t],
            Gate::CNOT(c, t) | Gate::CZ(c, t) => vec![c, t],
            Gate::CCNOT(c1, c2, t) => vec![c1, c2, t],
            Gate::Other => return None,
        })
    }

    /// True for a gate whose every entry is 0, ±1 or ±i (a unit monomial), so a merged leaf
    /// of such gates is kept as exact integers (zk-STARK.md §6.8, unrounded leaves).
    pub fn is_unit_monomial(&self) -> bool {
        matches!(
            self,
            Gate::X(_)
                | Gate::Y(_)
                | Gate::Z(_)
                | Gate::S(_)
                | Gate::CNOT(..)
                | Gate::CZ(..)
                | Gate::CCNOT(..)
        )
    }
}

#[derive(Deserialize)]
#[allow(dead_code)]
struct MeasureParams {
    qubit: usize,
    cbit: usize,
}

#[derive(Deserialize)]
#[allow(dead_code)]
struct IfParams {
    cbit: usize,
    value: u8,
    gate: Box<WireGate>,
}

/// wqc-core's `Gate`, as serde tags it.
#[derive(Deserialize)]
#[serde(tag = "type", content = "params")]
#[allow(clippy::upper_case_acronyms, dead_code)]
enum WireGate {
    H(usize),
    X(usize),
    Y(usize),
    Z(usize),
    T(usize),
    S(usize),
    CNOT(usize, usize),
    CZ(usize, usize),
    RX(usize, f64),
    RY(usize, f64),
    RZ(usize, f64),
    CCNOT(usize, usize, usize),
    MEASURE(MeasureParams),
    RESET(usize),
    IF(IfParams),
}

/// Reads a wqc-core gate list.
pub fn parse_circuit(json: &str) -> Result<Vec<Gate>, Error> {
    let wire: Vec<WireGate> =
        serde_json::from_str(json).map_err(|e| Error::Invalid(format!("circuit JSON: {e}")))?;
    Ok(wire
        .into_iter()
        .map(|g| match g {
            WireGate::H(t) => Gate::H(t),
            WireGate::X(t) => Gate::X(t),
            WireGate::Y(t) => Gate::Y(t),
            WireGate::Z(t) => Gate::Z(t),
            WireGate::T(t) => Gate::T(t),
            WireGate::S(t) => Gate::S(t),
            WireGate::CNOT(c, t) => Gate::CNOT(c, t),
            WireGate::CZ(c, t) => Gate::CZ(c, t),
            WireGate::RX(t, a) => Gate::RX(t, a),
            WireGate::RY(t, a) => Gate::RY(t, a),
            WireGate::RZ(t, a) => Gate::RZ(t, a),
            WireGate::CCNOT(a, b, c) => Gate::CCNOT(a, b, c),
            WireGate::MEASURE(_) | WireGate::RESET(_) | WireGate::IF(_) => Gate::Other,
        })
        .collect())
}

/// One operand of a tree node: a leaf of the network, or an earlier node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Operand {
    Ket0(u32),
    Gate(u32),
    Node(u32),
    Bra0(u32),
    Control(u32),
    Target(u32),
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TreeNode {
    pub op: String,
    pub left: Operand,
    pub right: Operand,
}

/// A network tree as wqc-core reads it (`ContractionTree` with `kind` `network`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofTree {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kind: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub site_order: Vec<u32>,
    pub nodes: Vec<TreeNode>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub peak_bytes: Option<u64>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub sliced: Vec<u32>,
}

impl ProofTree {
    /// Reads a network tree; refuses another kind, a site order, or an op other than
    /// `contract`.
    pub fn parse(json: &str) -> Result<Self, Error> {
        let tree: ProofTree =
            serde_json::from_str(json).map_err(|e| Error::Invalid(format!("tree JSON: {e}")))?;
        if tree.kind.as_deref() != Some("network") {
            return Err(Error::Invalid(
                "the proof tree is not a network tree".into(),
            ));
        }
        if !tree.site_order.is_empty() {
            return Err(Error::Invalid("a network tree has no site order".into()));
        }
        if tree.nodes.is_empty() {
            return Err(Error::Invalid("the proof tree has no node".into()));
        }
        if let Some(n) = tree.nodes.iter().find(|n| n.op != "contract") {
            return Err(Error::Invalid(format!("tree op {:?}", n.op)));
        }
        if tree.sliced.windows(2).any(|w| w[0] >= w[1]) {
            return Err(Error::Invalid("sliced edges must strictly ascend".into()));
        }
        Ok(tree)
    }

    /// The canonical encoding: what the orchestrator signs in the dispatch.
    pub fn canonical(&self) -> Vec<u8> {
        serde_json::to_vec(self).expect("a tree serializes")
    }

    /// blake3 of [`Self::canonical`]: the proof tree hash of the transcript and of B.8.
    pub fn hash(&self) -> [u8; 32] {
        *blake3::hash(&self.canonical()).as_bytes()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_tree_reencodes_to_the_dispatch_bytes() {
        let json = r#"{"kind":"network","nodes":[{"op":"contract","left":{"ket0":0},"right":{"gate":0}},{"op":"contract","left":{"bra0":0},"right":{"node":0}}],"peak_bytes":128}"#;
        let tree = ProofTree::parse(json).unwrap();
        assert_eq!(tree.canonical(), json.as_bytes());
        let sliced = r#"{"kind":"network","nodes":[{"op":"contract","left":{"control":1},"right":{"target":1}}],"peak_bytes":64,"sliced":[3,5]}"#;
        assert_eq!(
            ProofTree::parse(sliced).unwrap().canonical(),
            sliced.as_bytes()
        );
    }

    #[test]
    fn measurements_keep_their_index() {
        let g = parse_circuit(
            r#"[{"type":"H","params":0},{"type":"MEASURE","params":{"qubit":0,"cbit":0}},{"type":"RZ","params":[1,0.5]}]"#,
        )
        .unwrap();
        assert_eq!(g, vec![Gate::H(0), Gate::Other, Gate::RZ(1, 0.5)]);
    }
}
