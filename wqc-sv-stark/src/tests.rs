//! Run in release: debug builds assert AIR constraints inside `prove`, so the forgery tests
//! are ignored there.

use p3_field::{PrimeCharacteristicRing, PrimeField64};

use crate::digest::*;
use crate::exec::*;
use crate::leaf::{
    build, build_with, build_with_tamper, reduce_words, statement, Dispatch, Leaf, LeafProof,
    STATEMENT_LEN,
};
use crate::recursion::{verify, Aggregation, Layer, RecursionProof};
use crate::{Error, FriParams, SecurityLevel, F, MAX_QUBITS};

const CTX: [u64; 4] = [1, 2, 3, 4];
const FRI: FriParams = FriParams::TESTING;

fn gates() -> Vec<Gate> {
    vec![
        Gate::h(0),
        Gate::cnot(0, 1),
        Gate::cnot(1, 2),
        Gate::ry(2, 0.7),
        Gate::cnot(2, 0),
        Gate::rz(1, 1.3),
        Gate::t(0),
        Gate::h(2),
    ]
}

fn leaf(tamper: Tamper) -> Leaf {
    build_with_tamper(FRI, 3, gates(), None, None, tamper).unwrap()
}

fn honest_statement() -> Vec<F> {
    statement(CTX, terminal_digest(&execute(3, &gates()).1)).unwrap()
}

fn layer1(l: &Leaf, p: &LeafProof) -> (Layer, RecursionProof) {
    let layer = Layer::over_leaf_with(l, p, FRI).unwrap();
    let out = layer.prove(&p.proof, &p.statement).unwrap();
    (layer, out)
}

#[test]
fn honest_leaf_exports_the_native_digest() {
    let l = leaf(Tamper::None);
    let p = l.prove(CTX).unwrap();
    assert_eq!(p.statement, honest_statement());
    l.verify(&p.proof, &p.statement).unwrap();
    assert_eq!(
        p.proof.non_primitives.len(),
        7,
        "statement + boundary, range, digest, perm + the two non-empty gate tables (4 + 1 steps)"
    );
}

/// Pins the digest's Poseidon2 constants (seeded with 7), sponge layout and the fixed-point
/// arithmetic (scale, rounding): a change to any changes what every published digest means.
#[test]
fn bell_state_digest_known_answer() {
    let fin = execute(2, &[Gate::h(0), Gate::cnot(0, 1)]).1;
    assert_eq!(
        terminal_digest(&fin),
        [
            14306323836031323521,
            6475076262719947663,
            3943220118981982523,
            6299049981826024799
        ]
    );
}

#[test]
fn statement_side_mismatches_are_rejected() {
    let l = leaf(Tamper::None);
    let p = l.prove(CTX).unwrap();
    let mut relabelled = p.statement.clone();
    relabelled[0] = F::from_u64(9);
    assert!(l.verify(&p.proof, &relabelled).is_err());
    let mut other = execute(3, &gates()).1;
    other[5].1 += 1;
    let wrong_digest = statement(CTX, terminal_digest(&other)).unwrap();
    assert!(l.verify(&p.proof, &wrong_digest).is_err());
    let mut g2 = gates();
    g2[3] = Gate::ry(2, 0.71);
    let other_circuit = build_with(FRI, 3, g2).unwrap();
    assert!(other_circuit.verify(&p.proof, &p.statement).is_err());
}

#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn forged_traces_are_rejected() {
    for t in [
        Tamper::GateOutput,
        Tamper::ReadMismatch,
        Tamper::Remainder,
        Tamper::DigestSwap,
    ] {
        let l = leaf(t);
        // The statement a forger claims: the one its forged execution exported.
        let p = l.prove(CTX).unwrap();
        assert!(l.verify(&p.proof, &p.statement).is_err(), "{t:?} accepted");
    }
}

#[test]
fn tampered_table_manifest_is_rejected() {
    let l = leaf(Tamper::None);
    let honest = l.prove(CTX).unwrap();
    let mut dropped = l.prove(CTX).unwrap();
    dropped.proof.non_primitives.pop();
    assert!(l.verify(&dropped.proof, &dropped.statement).is_err());
    let mut swapped = l.prove(CTX).unwrap();
    swapped.proof.non_primitives.swap(1, 2);
    assert!(l.verify(&swapped.proof, &swapped.statement).is_err());
    let mut renamed = l.prove(CTX).unwrap();
    renamed.proof.non_primitives[1].op_type = p3_circuit::ops::NpoTypeId::new("wqc/other");
    assert!(l.verify(&renamed.proof, &renamed.statement).is_err());
    // The trusted recursion layer rejects them too.
    let layer = Layer::over_leaf_with(&l, &honest, FRI).unwrap();
    for bad in [&dropped, &swapped, &renamed] {
        assert!(layer.prove(&bad.proof, &bad.statement).is_err());
    }
}

#[test]
fn invalid_circuits_are_rejected_at_build() {
    let invalid =
        |n: usize, g: Vec<Gate>| matches!(build_with(FRI, n, g), Err(Error::InvalidCircuit(_)));
    assert!(invalid(0, vec![]));
    assert!(invalid(MAX_QUBITS + 1, vec![]));
    assert!(invalid(1, vec![Gate::h(1)]));
    assert!(invalid(2, vec![Gate::cnot(2, 0)]));
    assert!(invalid(2, vec![Gate::cnot(1, 1)]));
    let matrix = |m: [(f64, f64); 4]| Gate::from_f64(0, vec![], m);
    let id = [(1.0, 0.0), (0.0, 0.0), (0.0, 0.0), (1.0, 0.0)];
    assert!(invalid(3, vec![Gate::from_f64(0, vec![1, 1], id)]));
    assert!(invalid(
        1,
        vec![matrix([(2.0, 0.0), (0.0, 0.0), (0.0, 0.0), (1.0, 0.0)])]
    ));
    // Not unitary, though every entry is at most 1: a short column, then unit columns that
    // are not orthogonal (real and imaginary inner product).
    assert!(invalid(
        1,
        vec![matrix([(1.0, 0.0), (0.0, 0.0), (0.0, 0.0), (0.5, 0.0)])]
    ));
    assert!(invalid(
        1,
        vec![matrix([(1.0, 0.0), (1.0, 0.0), (0.0, 0.0), (0.0, 0.0)])]
    ));
    let r = std::f64::consts::FRAC_1_SQRT_2;
    assert!(invalid(
        1,
        vec![matrix([(r, 0.0), (0.0, r), (r, 0.0), (0.0, r)])]
    ));
    // A non-finite entry rounds to 0 instead of saturating, and is rejected without panic.
    assert!(invalid(
        1,
        vec![matrix([
            (f64::NEG_INFINITY, 0.0),
            (0.0, 0.0),
            (0.0, 0.0),
            (1.0, 0.0)
        ])]
    ));
    // A NaN or infinite angle gives NaN entries, hence the zero matrix.
    assert!(invalid(1, vec![Gate::rx(0, f64::NAN)]));
    assert!(invalid(1, vec![Gate::rz(0, f64::INFINITY)]));
}

#[test]
fn non_canonical_statement_values_are_rejected() {
    let p = <F as p3_field::PrimeField64>::ORDER_U64;
    assert!(statement([p, 0, 0, 0], [0; 4]).is_err());
    assert!(statement([0; 4], [0, 0, 0, u64::MAX]).is_err());
    assert!(statement([p - 1, 0, 0, 0], [0; 4]).is_ok());
}

#[test]
fn proof_codec_roundtrip() {
    use crate::leaf::{decode_proof, encode_proof};
    let l = leaf(Tamper::None);
    let p = l.prove(CTX).unwrap();
    let mut bytes = encode_proof(&p.proof);
    let back = decode_proof(&bytes).unwrap();
    // The verifier outlives the leaf and its proving data.
    let v = l.leaf_verifier();
    drop(l);
    v.verify(&back, &p.statement).unwrap();
    assert!(v.sampling().is_none());
    bytes.push(0);
    assert!(decode_proof(&bytes).is_err());
    assert!(decode_proof(&bytes[..bytes.len() / 2]).is_err());
}

/// `gate_rows` counts `2^(n−1)` rows per fused gate that rounds, without building.
#[test]
fn gate_rows_count_rounding_steps() {
    use crate::leaf::gate_rows;
    let cases: [(usize, Vec<Gate>, usize); 6] = [
        (4, vec![], 0),
        (4, vec![Gate::h(0)], 1),
        // Monomial gates fold into the frame.
        (
            4,
            vec![Gate::x(0), Gate::cnot(0, 1), Gate::cz(1, 2), Gate::s(3)],
            0,
        ),
        // A run of single-qubit gates fuses into one; H·H fuses to the identity.
        (4, vec![Gate::h(0), Gate::t(0), Gate::rz(0, 0.3)], 1),
        (4, vec![Gate::h(0), Gate::h(0)], 0),
        // The CNOT flushes the pending H, so the second H is another step.
        (4, vec![Gate::h(0), Gate::cnot(0, 1), Gate::h(0)], 2),
    ];
    for (n, g, steps) in cases {
        assert_eq!(gate_rows(n, &g).unwrap(), steps << (n - 1), "{g:?}");
    }
    let g = gates();
    assert_eq!(
        gate_rows(3, &g).unwrap(),
        plan(3, &g).steps << 2,
        "matches the executor's plan"
    );
    assert!(gate_rows(0, &[]).is_err());
    assert!(gate_rows(MAX_QUBITS + 1, &[]).is_err());
    assert!(gate_rows(2, &[Gate::h(2)]).is_err());
    assert!(gate_rows(2, &[Gate::rx(0, f64::NAN)]).is_err());
}

/// `build` refuses more than `MAX_ROWS` gate rows before preparing anything; `gate_rows`
/// still reports them.
#[test]
fn build_rejects_too_many_rows() {
    use crate::leaf::gate_rows;
    use crate::MAX_ROWS;
    let n = MAX_QUBITS;
    let steps = (MAX_ROWS >> (n - 1)) + 1;
    let g: Vec<Gate> = (0..steps)
        .flat_map(|_| [Gate::h(0), Gate::cnot(0, 1)])
        .collect();
    assert_eq!(gate_rows(n, &g).unwrap(), steps << (n - 1));
    let Err(Error::InvalidCircuit(m)) = build(SecurityLevel::Low, n, g) else {
        panic!("built a leaf over the row limit");
    };
    assert!(m.contains("gate rows"), "{m}");
}

/// The wire circuit is wqc-core's gate JSON and gives the same gates.
#[test]
fn wire_circuit_matches_core_gates() {
    use crate::born::Measure;
    use crate::wire::parse_circuit;
    let json = r#"[{"type":"H","params":0},{"type":"CNOT","params":[0,1]},
        {"type":"CNOT","params":[1,2]},{"type":"RY","params":[2,0.7]},
        {"type":"CNOT","params":[2,0]},{"type":"RZ","params":[1,1.3]},
        {"type":"T","params":0},{"type":"H","params":2},
        {"type":"MEASURE","params":{"qubit":2,"cbit":0}},
        {"type":"MEASURE","params":{"qubit":0,"cbit":1}}]"#;
    let c = parse_circuit(json).unwrap();
    assert_eq!(execute(3, &c.gates).1, execute(3, &gates()).1);
    assert_eq!(
        c.measures,
        [Measure { qubit: 2, cbit: 0 }, Measure { qubit: 0, cbit: 1 }]
    );
    let all = r#"[{"type":"X","params":0},{"type":"Y","params":1},{"type":"Z","params":2},
        {"type":"S","params":0},{"type":"CZ","params":[0,1]},{"type":"RX","params":[1,-0.25]},
        {"type":"CCNOT","params":[0,1,2]}]"#;
    let want = [
        Gate::x(0),
        Gate::y(1),
        Gate::z(2),
        Gate::s(0),
        Gate::cz(0, 1),
        Gate::rx(1, -0.25),
        Gate::ccnot(0, 1, 2),
    ];
    assert_eq!(
        execute(3, &parse_circuit(all).unwrap().gates).1,
        execute(3, &want).1
    );
    // An angle reads to the exact f64 Go marshals (shortest round-trip digits).
    let a = 0.1f64 + 0.2;
    let c = parse_circuit(&format!(r#"[{{"type":"RZ","params":[0,{a}]}}]"#)).unwrap();
    assert_eq!(execute(1, &c.gates).1, execute(1, &[Gate::rz(0, a)]).1);
    for bad in [
        r#"[{"type":"RESET","params":0}]"#,
        r#"[{"type":"IF","params":{"cbit":0,"value":1,"gate":{"type":"X","params":0}}}]"#,
        r#"[{"type":"MEASURE","params":{"qubit":0,"cbit":0}},{"type":"H","params":0}]"#,
        r#"[{"type":"U3","params":[0,1,2,3]}]"#,
        r#"[{"type":"H","params":[0,1]}]"#,
        r#"{"type":"H","params":0}"#,
    ] {
        assert!(parse_circuit(bad).is_err(), "{bad}");
    }
}

/// Counts JSON round-trips through the canonical form, and only that form is accepted.
#[test]
fn wire_counts_are_canonical() {
    use crate::born::{Measure, Sampling};
    use crate::wire::{counts_json, parse_counts};
    let s = Sampling {
        measures: vec![Measure { qubit: 0, cbit: 0 }],
        cbits: 3,
        shots: 10,
    };
    let counts = vec![4, 0, 0, 1, 0, 0, 5, 0];
    let json = counts_json(&counts, 3);
    assert_eq!(json, r#"{"counts":{"000":4,"011":1,"110":5},"shots":10}"#);
    assert_eq!(parse_counts(&json, &s).unwrap(), counts);
    // One cbit still pads the vector to four entries.
    let one = Sampling {
        cbits: 1,
        ..s.clone()
    };
    assert_eq!(
        parse_counts(r#"{"counts":{"0":3,"1":7},"shots":10}"#, &one).unwrap(),
        [3, 7, 0, 0]
    );
    for bad in [
        r#"{"counts":{"000":4,"011":1,"110":5},"shots":11}"#,
        r#"{"counts":{"000":4,"011":1,"110":4},"shots":10}"#,
        r#"{"counts":{"000":4,"011":1,"110":5,"111":0},"shots":10}"#,
        r#"{"counts":{"00":4,"011":1,"110":5},"shots":10}"#,
        r#"{"counts":{"000":4,"012":1,"110":5},"shots":10}"#,
        r#"{"counts":{"000":4,"+11":1,"110":5},"shots":10}"#,
        r#"{"counts":{"000":4,"011":1,"110":18446744073709551615},"shots":10}"#,
        r#"{"counts":{"000":10},"shots":10,"seed":1}"#,
        r#"{"counts":{"000":10}}"#,
        // Same counts, not the canonical bytes.
        r#"{"counts":{"110":5,"000":4,"011":1},"shots":10}"#,
        r#"{"counts": {"000":4,"011":1,"110":5},"shots":10}"#,
        r#"{"shots":10,"counts":{"000":4,"011":1,"110":5}}"#,
        r#"{"counts":{"000":4,"011":1,"110":5,"110":5},"shots":10}"#,
        r#"{"counts":{"000":4,"011":1,"110":05},"shots":10}"#,
    ] {
        assert!(parse_counts(bad, &s).is_err(), "{bad}");
    }
    // A sampling out of range is refused rather than sized.
    assert!(parse_counts(
        &json,
        &Sampling {
            cbits: 64,
            ..s.clone()
        }
    )
    .is_err());
}

#[test]
fn recursion_layers_verify_against_the_leaf_statement() {
    let l = leaf(Tamper::None);
    let p = l.prove(CTX).unwrap();
    let (layer, r1) = layer1(&l, &p);
    verify(&layer.verifier(), &r1.proof, &p.statement).unwrap();
    let mut wrong = p.statement.clone();
    wrong[4] += F::ONE;
    assert!(verify(&layer.verifier(), &r1.proof, &wrong).is_err());

    let layer2 = Layer::over_layer_with(layer.verifier(), &r1, FRI).unwrap();
    let r2 = layer2.prove(&r1.proof, &r1.statement).unwrap();
    verify(&layer2.verifier(), &r2.proof, &p.statement).unwrap();
}

#[test]
fn aggregation_verifies_against_left_then_right() {
    let l = leaf(Tamper::None);
    let (pa, pb) = (l.prove(CTX).unwrap(), l.prove([5, 6, 7, 8]).unwrap());
    let layer = Layer::over_leaf_with(&l, &pa, FRI).unwrap();
    let ra = layer.prove(&pa.proof, &pa.statement).unwrap();
    let rb = layer.prove(&pb.proof, &pb.statement).unwrap();
    let agg = Aggregation::new_with((layer.verifier(), &ra), (layer.verifier(), &rb), FRI).unwrap();
    let root = agg.prove(&ra, &rb).unwrap();
    let both: Vec<F> = pa.statement.iter().chain(&pb.statement).copied().collect();
    assert_eq!(root.statement, both);
    verify(&agg.verifier(), &root.proof, &both).unwrap();
    let swapped: Vec<F> = pb.statement.iter().chain(&pa.statement).copied().collect();
    assert!(verify(&agg.verifier(), &root.proof, &swapped).is_err());
}

#[test]
fn recursion_rejects_another_circuits_leaf() {
    let l = leaf(Tamper::None);
    let p = l.prove(CTX).unwrap();
    let layer = Layer::over_leaf_with(&l, &p, FRI).unwrap();
    let mut g2 = gates();
    g2[3] = Gate::ry(2, 0.71);
    let other = build_with(FRI, 3, g2).unwrap().prove(CTX).unwrap();
    assert!(layer.prove(&other.proof, &other.statement).is_err());
}

#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn recursion_rejects_forged_leaves() {
    let l = leaf(Tamper::None);
    let honest = l.prove(CTX).unwrap();
    let layer = Layer::over_leaf_with(&l, &honest, FRI).unwrap();
    for t in [
        Tamper::GateOutput,
        Tamper::ReadMismatch,
        Tamper::Remainder,
        Tamper::DigestSwap,
    ] {
        let forged = leaf(t).prove(CTX).unwrap();
        assert!(
            layer.prove(&forged.proof, &forged.statement).is_err(),
            "{t:?} accepted by recursion"
        );
    }
}

#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn eight_qubit_smoke() {
    let n = 8;
    let g: Vec<Gate> = (0..32)
        .map(|k| match k % 4 {
            0 => Gate::h(k % n),
            1 => Gate::cnot(k % n, (k + 1) % n),
            2 => Gate::ry(k % n, 0.1 * k as f64),
            _ => Gate::t(k % n),
        })
        .collect();
    let l = build_with(FRI, n, g.clone()).unwrap();
    let p = l.prove(CTX).unwrap();
    assert_eq!(
        p.statement,
        statement(CTX, terminal_digest(&execute(n, &g).1)).unwrap()
    );
    l.verify(&p.proof, &p.statement).unwrap();
}

/// wqc-core's gate set, applied with the formulas of its dense engine (`tn/dense.rs`). This is
/// a copy (wqc-core is meant to depend on this crate, so it cannot be imported here), and it
/// does not follow changes to the core by itself: a change there must be mirrored here.
#[derive(Clone, Copy)]
enum CoreGate {
    H(usize),
    X(usize),
    Y(usize),
    Z(usize),
    T(usize),
    S(usize),
    Cnot(usize, usize),
    Cz(usize, usize),
    Rx(usize, f64),
    Ry(usize, f64),
    Rz(usize, f64),
    Ccnot(usize, usize, usize),
}

type Cx = (f64, f64);

fn cmul(a: Cx, b: Cx) -> Cx {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}

fn cadd(a: Cx, b: Cx) -> Cx {
    (a.0 + b.0, a.1 + b.1)
}

fn core_apply(st: &mut [Cx], g: CoreGate) {
    let unary = |st: &mut [Cx], t: usize, ctrl: &[usize], f: &dyn Fn(Cx, Cx) -> (Cx, Cx)| {
        for j in 0..st.len() {
            if (j >> t) & 1 == 0 && ctrl.iter().all(|&c| (j >> c) & 1 == 1) {
                let (a, b) = f(st[j], st[j | (1 << t)]);
                st[j] = a;
                st[j | (1 << t)] = b;
            }
        }
    };
    let r = std::f64::consts::FRAC_1_SQRT_2;
    let i = (0.0, 1.0);
    let neg = |a: Cx| (-a.0, -a.1);
    match g {
        CoreGate::H(t) => unary(st, t, &[], &|a, b| {
            (cmul(cadd(a, b), (r, 0.0)), cmul(cadd(a, neg(b)), (r, 0.0)))
        }),
        CoreGate::X(t) => unary(st, t, &[], &|a, b| (b, a)),
        CoreGate::Y(t) => unary(st, t, &[], &|a, b| (cmul(b, neg(i)), cmul(a, i))),
        CoreGate::Z(t) => unary(st, t, &[], &|a, b| (a, neg(b))),
        CoreGate::S(t) => unary(st, t, &[], &|a, b| (a, cmul(b, i))),
        CoreGate::T(t) => unary(st, t, &[], &|a, b| (a, cmul(b, (r, r)))),
        CoreGate::Cnot(c, t) => unary(st, t, &[c], &|a, b| (b, a)),
        CoreGate::Cz(c, t) => unary(st, t, &[c], &|a, b| (a, neg(b))),
        CoreGate::Rx(t, th) => {
            let (s, c) = (th / 2.0).sin_cos();
            unary(st, t, &[], &|a, b| {
                (
                    cadd(cmul(a, (c, 0.0)), cmul(b, (0.0, -s))),
                    cadd(cmul(a, (0.0, -s)), cmul(b, (c, 0.0))),
                )
            })
        }
        CoreGate::Ry(t, th) => {
            let (s, c) = (th / 2.0).sin_cos();
            unary(st, t, &[], &|a, b| {
                (
                    cadd(cmul(a, (c, 0.0)), cmul(b, (-s, 0.0))),
                    cadd(cmul(a, (s, 0.0)), cmul(b, (c, 0.0))),
                )
            })
        }
        CoreGate::Rz(t, th) => {
            let (s, c) = (th / 2.0).sin_cos();
            unary(st, t, &[], &|a, b| (cmul(a, (c, -s)), cmul(b, (c, s))))
        }
        CoreGate::Ccnot(c1, c2, t) => unary(st, t, &[c1, c2], &|a, b| (b, a)),
    }
}

fn to_leaf(g: CoreGate) -> Gate {
    match g {
        CoreGate::H(t) => Gate::h(t),
        CoreGate::X(t) => Gate::x(t),
        CoreGate::Y(t) => Gate::y(t),
        CoreGate::Z(t) => Gate::z(t),
        CoreGate::T(t) => Gate::t(t),
        CoreGate::S(t) => Gate::s(t),
        CoreGate::Cnot(c, t) => Gate::cnot(c, t),
        CoreGate::Cz(c, t) => Gate::cz(c, t),
        CoreGate::Rx(t, th) => Gate::rx(t, th),
        CoreGate::Ry(t, th) => Gate::ry(t, th),
        CoreGate::Rz(t, th) => Gate::rz(t, th),
        CoreGate::Ccnot(c1, c2, t) => Gate::ccnot(c1, c2, t),
    }
}

/// Every gate, with controls on both sides of the target, so a phase or orientation mismatch
/// with the core shows up in the final state.
fn all_gates() -> Vec<CoreGate> {
    use CoreGate::*;
    vec![
        H(0),
        H(1),
        H(2),
        Rx(0, 0.37),
        Ry(1, -1.1),
        Rz(2, 2.3),
        Y(0),
        S(1),
        T(2),
        Cnot(2, 0),
        Cz(0, 2),
        Ccnot(0, 2, 1),
        Z(1),
        X(2),
        Ccnot(2, 1, 0),
        Rx(2, -2.9),
        S(0),
        T(1),
        Y(2),
        Cnot(0, 1),
        Cz(1, 0),
    ]
}

/// Each gate once, after a preparation that leaves a generic state, so even a global-phase
/// mismatch with the core (which changes the digest) shows up; a gate appearing twice could
/// cancel its own phase error.
#[test]
fn every_gate_matches_the_core_engine() {
    use CoreGate::*;
    let scale = crate::exec::S as f64;
    let n = 3;
    let prep = [
        H(0),
        H(1),
        H(2),
        Ry(0, 0.3),
        Rx(1, 0.7),
        Rz(2, 1.1),
        Cnot(0, 2),
    ];
    for (k, g) in all_gates().into_iter().enumerate() {
        let core: Vec<CoreGate> = prep.iter().copied().chain([g]).collect();
        let mut reference = vec![(0.0, 0.0); 1 << n];
        reference[0] = (1.0, 0.0);
        for &c in &core {
            core_apply(&mut reference, c);
        }
        let fixed = execute(n, &core.iter().map(|&c| to_leaf(c)).collect::<Vec<_>>()).1;
        let err = fixed
            .iter()
            .zip(&reference)
            .map(|(a, b)| {
                (a.0 as f64 / scale - b.0)
                    .abs()
                    .max((a.1 as f64 / scale - b.1).abs())
            })
            .fold(0.0, f64::max);
        assert!(
            err < 1e-6,
            "gate {k} of all_gates() drifts from the core engine by {err}"
        );
    }
}

#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn every_gate_proves_and_verifies() {
    let gates: Vec<Gate> = all_gates().into_iter().map(to_leaf).collect();
    let l = build_with(FRI, 3, gates.clone()).unwrap();
    let p = l.prove(CTX).unwrap();
    assert_eq!(
        p.statement,
        statement(CTX, terminal_digest(&execute(3, &gates).1)).unwrap()
    );
    l.verify(&p.proof, &p.statement).unwrap();
}

/// The L2 distance from the ideal state grows by at most `ρ + ‖M̃ − U‖·‖ψ̃‖` per gate, where
/// `ρ = √(2^(n+1))·2^-(LOG_S+1)` is the output rounding and `‖M̃ − U‖ ≤ √8·2^-(LOG_S+1)` the
/// matrix quantization; `‖ψ̃‖ ≤ 2` is generous.
#[test]
fn rounding_error_stays_within_the_bound() {
    use CoreGate::*;
    let (n, count) = (10usize, 400usize);
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    let mut next = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let circuit: Vec<CoreGate> = (0..count)
        .map(|_| {
            let t = (next() % n as u64) as usize;
            let c = (t + 1 + (next() % (n as u64 - 1)) as usize) % n;
            let th = ((next() % 10_000) as f64 / 10_000.0 - 0.5) * std::f64::consts::TAU;
            match next() % 12 {
                0 => H(t),
                1 => X(t),
                2 => Y(t),
                3 => Z(t),
                4 => S(t),
                5 => T(t),
                6 => Cnot(c, t),
                7 => Cz(c, t),
                8 => Ccnot(c, (c + 1 + (c + 1 == t) as usize) % n, t),
                9 => Rx(t, th),
                10 => Ry(t, th),
                _ => Rz(t, th),
            }
        })
        .filter(|g| !matches!(*g, Ccnot(c1, c2, t) if c1 == t || c2 == t || c1 == c2))
        .collect();
    let mut reference = vec![(0.0, 0.0); 1 << n];
    reference[0] = (1.0, 0.0);
    for &g in &circuit {
        core_apply(&mut reference, g);
    }
    let fixed = execute(n, &circuit.iter().map(|&g| to_leaf(g)).collect::<Vec<_>>()).1;
    let scale = crate::exec::S as f64;
    let err = fixed
        .iter()
        .zip(&reference)
        .map(|(a, b)| (a.0 as f64 / scale - b.0).powi(2) + (a.1 as f64 / scale - b.1).powi(2))
        .sum::<f64>()
        .sqrt();
    let ulp = 0.5 / scale;
    // Fused gates count once.
    let gates: Vec<Gate> = circuit.iter().map(|&g| to_leaf(g)).collect();
    let fused = fuse(n, &gates).len();
    assert!(fused < circuit.len());
    let bound = fused as f64 * ((2f64.powi(n as i32 + 1)).sqrt() + 2.0 * 8f64.sqrt()) * ulp;
    assert!(circuit.len() > count * 9 / 10);
    eprintln!("L2 error {err:.2e}, bound {bound:.2e}");
    assert!(err <= bound, "L2 error {err} above the bound {bound}");
    // Sanity check, not a theorem: nearest rounding is unbiased, so the error walks rather
    // than drifts and lands far inside the bound. The margin is empirical for this fixed
    // circuit; revisit it if the generator or gate mix changes.
    assert!(err <= bound / 20.0, "L2 error {err} vs bound {bound}");
}

/// Pins the rotation quantization: entries come from the pinned `libm`, and a change there
/// would change the circuit every party derives.
#[test]
fn rotation_matrices_known_answer() {
    let ms: Vec<_> = [Gate::rx(0, 0.37), Gate::ry(0, -1.1), Gate::rz(0, 2.3)]
        .into_iter()
        .map(|g| g.m)
        .collect();
    assert_eq!(
        ms,
        vec![
            [
                (263854941, 0),
                (0, -49377772),
                (0, -49377772),
                (263854941, 0)
            ],
            [
                (228847809, 0),
                (140307785, 0),
                (-140307785, 0),
                (228847809, 0)
            ],
            [
                (109652512, -245018205),
                (0, 0),
                (0, 0),
                (109652512, 245018205)
            ],
        ]
    );
}

#[test]
fn tiers_map_to_leaf_parameters() {
    use SecurityLevel::*;
    let leaf = |l| FriParams::leaf(l);
    assert_eq!(
        [Low, Normal, High, Ultra].map(|l| leaf(l).num_queries),
        [22, 32, 37, 42]
    );
    assert_eq!(
        [Low, Normal, High, Ultra].map(|l| leaf(l).conjectured_bits()),
        [60, 80, 90, 100]
    );
    for l in [Low, Normal, High, Ultra] {
        // Rate and PoW are shared, so prove cost is (nearly) the same at every tier.
        assert_eq!((leaf(l).log_blowup, leaf(l).query_pow_bits), (2, 16));
        // The built-in descriptor accepts every tier.
        let _ = leaf(l).config();
    }
    assert_eq!(FriParams::RECURSION.conjectured_bits(), 100);
    let _ = FriParams::RECURSION.config();
}

/// Trimmed and case-insensitive like v1; empty is `ultra`; unknown names are rejected rather
/// than falling back as v1 does.
#[test]
fn security_level_names_parse_like_v1() {
    use SecurityLevel::*;
    let cases = [
        ("low", Some(Low)),
        (" Normal ", Some(Normal)),
        ("HIGH", Some(High)),
        ("ultra", Some(Ultra)),
        ("", Some(Ultra)),
        ("  ", Some(Ultra)),
        ("medium", None),
    ];
    for (name, want) in cases {
        assert_eq!(SecurityLevel::parse(name), want, "{name:?}");
    }
}

/// A tier is part of the leaf's verifier: a proof verifies only at the tier it was proved at.
/// The public recursion constructors (fixed `RECURSION` parameters) take leaves of any tier, up
/// to an aggregation; an `ultra` leaf proves too.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn a_leaf_verifies_only_at_its_own_tier() {
    let low = build(SecurityLevel::Low, 3, gates()).unwrap();
    let normal = build(SecurityLevel::Normal, 3, gates()).unwrap();
    let p = low.prove(CTX).unwrap();
    low.verify(&p.proof, &p.statement).unwrap();
    assert!(normal.verify(&p.proof, &p.statement).is_err());

    let ultra = build(SecurityLevel::Ultra, 3, gates()).unwrap();
    let u = ultra.prove([5, 6, 7, 8]).unwrap();
    ultra.verify(&u.proof, &u.statement).unwrap();
    assert!(normal.verify(&u.proof, &u.statement).is_err());

    let low_layer = Layer::over_leaf(&low, &p).unwrap();
    let ultra_layer = Layer::over_leaf(&ultra, &u).unwrap();
    let rl = low_layer.prove(&p.proof, &p.statement).unwrap();
    let ru = ultra_layer.prove(&u.proof, &u.statement).unwrap();
    verify(&low_layer.verifier(), &rl.proof, &p.statement).unwrap();
    verify(&ultra_layer.verifier(), &ru.proof, &u.statement).unwrap();
    // The first layer's verifier depends on the leaf's tier.
    assert!(verify(&ultra_layer.verifier(), &rl.proof, &p.statement).is_err());

    let agg = Aggregation::new((low_layer.verifier(), &rl), (ultra_layer.verifier(), &ru)).unwrap();
    let root = agg.prove(&rl, &ru).unwrap();
    verify(&agg.verifier(), &root.proof, &root.statement).unwrap();
}

/// The unfolded semantics: every gate executed on the dense state, rounding each output.
fn naive_execute(n: usize, gates: &[Gate]) -> Vec<C> {
    let mut st = vec![(0i64, 0i64); 1 << n];
    st[0] = (S, 0);
    for g in gates {
        let prev = st.clone();
        for i in 0..1usize << n {
            if (i >> g.target) & 1 == 1 || !g.controls.iter().all(|&c| (i >> c) & 1 == 1) {
                continue;
            }
            let j = i | 1 << g.target;
            let (a, b) = (prev[i], prev[j]);
            let out = |m0: C, m1: C| {
                let (x, y) = (cm(m0, a), cm(m1, b));
                round_div((x.0 + y.0, x.1 + y.1)).0
            };
            st[i] = out(g.m[0], g.m[1]);
            st[j] = out(g.m[2], g.m[3]);
        }
    }
    st
}

fn random_circuit(n: usize, count: usize, seed: u64) -> Vec<Gate> {
    let mut s = seed | 1;
    let mut next = move || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s
    };
    (0..count)
        .filter_map(|_| {
            let t = (next() % n as u64) as usize;
            let c1 = (next() % n as u64) as usize;
            let c2 = (next() % n as u64) as usize;
            let th = ((next() % 10_000) as f64 / 10_000.0 - 0.5) * std::f64::consts::TAU;
            let two = c1 != t;
            let three = two && c2 != t && c2 != c1;
            Some(match next() % 12 {
                0 => Gate::h(t),
                1 => Gate::x(t),
                2 => Gate::y(t),
                3 => Gate::z(t),
                4 => Gate::s(t),
                5 => Gate::t(t),
                6 if two => Gate::cnot(c1, t),
                7 if two => Gate::cz(c1, t),
                8 if three => Gate::ccnot(c1, c2, t),
                9 => Gate::rx(t, th),
                10 => Gate::ry(t, th),
                11 => Gate::rz(t, th),
                _ => return None,
            })
        })
        .collect()
}

/// Folding monomial gates into the frame changes the rows, not the result: the final state
/// equals executing every fused gate densely, bit for bit, and only rounding ones get rows.
#[test]
fn folding_matches_dense_execution() {
    for n in 1..=6 {
        for seed in 0..40u64 {
            let gates = random_circuit(n, 60, seed * 7919 + n as u64);
            let (rows, fin) = execute(n, &gates);
            assert_eq!(fin, naive_execute(n, &fuse(n, &gates)), "n={n} seed={seed}");
            let rounding = fuse(n, &gates)
                .iter()
                .filter(|g| plan(n, std::slice::from_ref(g)).steps == 1)
                .count();
            assert_eq!(rows.len(), rounding << (n - 1));
        }
    }
}

/// Which gates fold: the seven monomial ones, and none of the rounding ones.
#[test]
fn monomial_gates_fold_and_rounding_gates_do_not() {
    let steps = |g: Gate| plan(3, &[g]).steps;
    for g in [
        Gate::x(0),
        Gate::y(1),
        Gate::z(2),
        Gate::s(0),
        Gate::cnot(0, 1),
        Gate::cz(2, 0),
        Gate::ccnot(0, 1, 2),
    ] {
        assert_eq!(steps(g), 0);
    }
    for g in [
        Gate::h(0),
        Gate::t(1),
        Gate::rx(2, 0.3),
        Gate::ry(0, 0.3),
        Gate::rz(1, 0.3),
    ] {
        assert_eq!(steps(g), 1);
    }
}

/// A circuit of monomial gates only has an empty gate table: the frame alone carries the
/// state to the digest.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn monomial_only_circuit_proves() {
    let gates = vec![
        Gate::x(0),
        Gate::cnot(0, 1),
        Gate::y(2),
        Gate::s(1),
        Gate::cz(1, 2),
        Gate::ccnot(0, 2, 1),
        Gate::z(0),
    ];
    assert_eq!(plan(3, &gates).steps, 0);
    let l = build_with(FRI, 3, gates.clone()).unwrap();
    let p = l.prove(CTX).unwrap();
    assert_eq!(
        p.statement,
        statement(CTX, terminal_digest(&naive_execute(3, &fuse(3, &gates)))).unwrap()
    );
    l.verify(&p.proof, &p.statement).unwrap();
}

/// A final frame with a quarter-turn phase on top of a non-empty gate table: the boundary's
/// `d·re + c·im` term is exercised only when monomial gates follow the last rounding step.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn final_frame_phase_after_rounding_gates_proves() {
    let mut g = gates();
    // The CNOT ends the rounding runs, so S and Y fold into the frame on their own.
    g.extend([Gate::cnot(0, 1), Gate::s(0), Gate::y(1), Gate::cnot(1, 2)]);
    let p = plan(3, &g);
    assert!(p.steps > 0);
    assert!(p.frame.phase.iter().any(|&k| k & 1 == 1));
    let l = build_with(FRI, 3, g.clone()).unwrap();
    let proof = l.prove(CTX).unwrap();
    assert_eq!(
        proof.statement,
        statement(CTX, terminal_digest(&naive_execute(3, &fuse(3, &g)))).unwrap()
    );
    l.verify(&proof.proof, &proof.statement).unwrap();
}

/// A rotation that quantizes to a monomial matrix folds like the fixed monomial gates.
#[test]
fn monomial_rotations_fold() {
    let pi = std::f64::consts::PI;
    for g in [Gate::rx(0, 0.0), Gate::rz(0, pi), Gate::ry(0, pi)] {
        assert_eq!(plan(1, &[g]).steps, 0);
    }
}

#[test]
fn rounding_steps_split_into_power_of_two_tables() {
    let cases = [
        (0, [0, 0, 0]),
        (1, [1, 0, 0]),
        (5, [4, 1, 0]),
        (7, [4, 2, 1]),
        (48, [32, 16, 0]),
        (49, [32, 16, 1]),
        (63, [32, 16, 15]),
        (64, [64, 0, 0]),
    ];
    for (steps, want) in cases {
        assert_eq!(chunk_steps(steps), want, "{steps}");
    }
    // Padding: the rows pad to at most a quarter more than needed, where one table could pad
    // to nearly double.
    for steps in 1..=4096usize {
        let padded: usize = chunk_steps(steps)
            .iter()
            .map(|&k| if k == 0 { 0 } else { k.next_power_of_two() })
            .sum();
        assert!(4 * padded <= 5 * steps + 4, "{steps}: {padded}");
    }
}

/// Seven rounding steps fill all three gate tables (4 + 2 + 1); the memory bus runs across them.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn rows_across_three_gate_tables_prove() {
    let gates = vec![
        Gate::h(0),
        Gate::cnot(0, 1),
        Gate::ry(1, 0.4),
        Gate::cz(1, 2),
        Gate::t(2),
        Gate::cnot(2, 0),
        Gate::rx(0, -0.9),
        Gate::s(2),
        Gate::h(2),
        Gate::cz(2, 1),
        Gate::rz(1, 1.7),
        Gate::cnot(1, 0),
        Gate::h(1),
    ];
    assert_eq!(chunk_steps(plan(3, &gates).steps), [4, 2, 1]);
    let l = build_with(FRI, 3, gates.clone()).unwrap();
    let p = l.prove(CTX).unwrap();
    assert_eq!(
        p.proof.non_primitives.len(),
        8,
        "statement + boundary, range, digest, perm + three gate tables"
    );
    assert_eq!(
        p.statement,
        statement(CTX, terminal_digest(&naive_execute(3, &fuse(3, &gates)))).unwrap()
    );
    l.verify(&p.proof, &p.statement).unwrap();
}

#[test]
fn split_rows_partitions_by_chunk_steps() {
    for n in 1..=4 {
        for steps in [0, 1, 5, 7, 48, 63] {
            let width = 3;
            let rows: Vec<usize> = (0..(steps << (n - 1)) * width).collect();
            let parts = split_rows(n, steps, width, &rows);
            let want = chunk_steps(steps).map(|k| (k << (n - 1)) * width);
            assert_eq!(parts.map(|p| p.len()), want, "n={n} steps={steps}");
            assert_eq!(parts.concat(), rows);
        }
    }
}

/// 48 rounding steps split 32 + 16 with the third gate table absent.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn two_gate_tables_with_the_third_absent_prove() {
    // Each CZ ends its rotation's run, so nothing fuses.
    let gates: Vec<Gate> = (0..48)
        .flat_map(|k| {
            [
                Gate::ry(k % 3, 0.1 + k as f64),
                Gate::cz(k % 3, (k + 1) % 3),
            ]
        })
        .collect();
    assert_eq!(chunk_steps(plan(3, &gates).steps), [32, 16, 0]);
    let l = build_with(FRI, 3, gates.clone()).unwrap();
    let p = l.prove(CTX).unwrap();
    assert_eq!(p.proof.non_primitives.len(), 7);
    assert_eq!(
        p.statement,
        statement(CTX, terminal_digest(&naive_execute(3, &fuse(3, &gates)))).unwrap()
    );
    l.verify(&p.proof, &p.statement).unwrap();
}

/// The fusion rule: a run of single-qubit gates on one qubit becomes one gate, ended only by a
/// gate that touches that qubit; runs are emitted where they end, then at the end by qubit.
#[test]
fn single_qubit_runs_fuse() {
    let pi = std::f64::consts::PI;
    // A lone gate is unchanged.
    for g in [Gate::h(0), Gate::rx(1, 0.3), Gate::t(2)] {
        assert_eq!(fuse(3, std::slice::from_ref(&g))[0].m, g.m);
    }
    // H·H is the identity (no rows), even across gates on other qubits.
    assert_eq!(
        plan(3, &[Gate::h(0), Gate::cnot(1, 2), Gate::h(0)]).steps,
        0
    );
    // A gate touching the qubit, as control or target, ends the run.
    assert_eq!(
        plan(3, &[Gate::h(0), Gate::cnot(0, 1), Gate::h(0)]).steps,
        2
    );
    assert_eq!(plan(3, &[Gate::h(0), Gate::cz(1, 0), Gate::h(0)]).steps, 2);
    for q in 0..3 {
        let g = [Gate::h(q), Gate::ccnot(0, 1, 2), Gate::h(q)];
        assert_eq!(plan(3, &g).steps, 2, "CCNOT touching qubit {q}");
    }
    // Monomial gates join the run: H·S·H is one step, H·Z·H = X folds.
    assert_eq!(plan(1, &[Gate::h(0), Gate::s(0), Gate::h(0)]).steps, 1);
    assert_eq!(plan(1, &[Gate::h(0), Gate::z(0), Gate::h(0)]).steps, 0);
    // RY(a)·RY(b) is RY(a + b) up to rounding a few entries.
    let f = fuse(1, &[Gate::ry(0, 0.4), Gate::ry(0, 0.9)]);
    assert_eq!(f.len(), 1);
    for (x, y) in f[0].m.iter().zip(Gate::ry(0, 1.3).m) {
        assert!((x.0 - y.0).abs() <= 1 && (x.1 - y.1).abs() <= 1);
    }
    // RZ(π/2)·RZ(π/2) = RZ(π), which is monomial.
    assert_eq!(
        plan(1, &[Gate::rz(0, pi / 2.0), Gate::rz(0, pi / 2.0)]).steps,
        0
    );
    // Emission order: qubit 1's run ends at the CNOT; the others follow by qubit.
    let order: Vec<(usize, usize)> = fuse(
        3,
        &[
            Gate::h(2),
            Gate::t(0),
            Gate::ry(1, 0.2),
            Gate::cnot(1, 2),
            Gate::rx(1, 0.5),
        ],
    )
    .iter()
    .map(|g| (g.target(), g.controls().len()))
    .collect();
    assert_eq!(order, vec![(1, 0), (2, 0), (2, 1), (0, 0), (1, 0)]);
}

/// Pins a fused matrix: the `f64` product's operation order is part of the circuit.
#[test]
fn fused_matrix_known_answer() {
    let f = fuse(
        1,
        &[Gate::h(0), Gate::t(0), Gate::rx(0, 0.37), Gate::ry(0, -1.1)],
    );
    assert_eq!(f.len(), 1);
    assert_eq!(
        f[0].m,
        [
            (249063269, 29659112),
            (69053900, -66158735),
            (2047191, 95609771),
            (-197086486, -155142167)
        ]
    );
}

/// Fusion lowers the error from the ideal state: fewer roundings.
#[test]
fn fusion_does_not_add_error() {
    for seed in 0..20u64 {
        let n = 4;
        let gates = random_circuit(n, 80, seed * 31 + 5);
        let unfused = naive_execute(n, &gates);
        let fused = execute(n, &gates).1;
        let mut reference = vec![(0.0f64, 0.0f64); 1 << n];
        reference[0] = (1.0, 0.0);
        for g in &gates {
            let prev = reference.clone();
            for i in 0..1usize << n {
                if (i >> g.target) & 1 == 1 || !g.controls.iter().all(|&c| (i >> c) & 1 == 1) {
                    continue;
                }
                let j = i | 1 << g.target;
                let m = g.f;
                let c =
                    |x: (f64, f64), y: (f64, f64)| (x.0 * y.0 - x.1 * y.1, x.0 * y.1 + x.1 * y.0);
                let (a, b) = (prev[i], prev[j]);
                let (p, q, r, s) = (c(m[0], a), c(m[1], b), c(m[2], a), c(m[3], b));
                reference[i] = (p.0 + q.0, p.1 + q.1);
                reference[j] = (r.0 + s.0, r.1 + s.1);
            }
        }
        let err = |v: &[C]| {
            v.iter()
                .zip(&reference)
                .map(|(a, b)| {
                    (a.0 as f64 / S as f64 - b.0).powi(2) + (a.1 as f64 / S as f64 - b.1).powi(2)
                })
                .sum::<f64>()
                .sqrt()
        };
        let (eu, ef) = (err(&unfused), err(&fused));
        assert!(
            ef <= eu * 1.5 + 1e-8,
            "seed={seed}: fused {ef:.2e} vs unfused {eu:.2e}"
        );
    }
}

/// Fusion preserves the circuit's unitary before any integer rounding: the fused gates'
/// unrounded matrices give the same `f64` state as the gates as written.
#[test]
fn fusion_preserves_the_unrounded_circuit() {
    let apply = |n: usize, gates: &[Gate]| {
        let mut st = vec![(0.0f64, 0.0f64); 1 << n];
        st[0] = (1.0, 0.0);
        let c = |x: (f64, f64), y: (f64, f64)| (x.0 * y.0 - x.1 * y.1, x.0 * y.1 + x.1 * y.0);
        for g in gates {
            let prev = st.clone();
            for i in 0..1usize << n {
                if (i >> g.target) & 1 == 1 || !g.controls.iter().all(|&k| (i >> k) & 1 == 1) {
                    continue;
                }
                let j = i | 1 << g.target;
                let (a, b) = (prev[i], prev[j]);
                let (p, q, r, s) = (c(g.f[0], a), c(g.f[1], b), c(g.f[2], a), c(g.f[3], b));
                st[i] = (p.0 + q.0, p.1 + q.1);
                st[j] = (r.0 + s.0, r.1 + s.1);
            }
        }
        st
    };
    for n in 1..=5 {
        for seed in 0..20u64 {
            let gates = random_circuit(n, 60, seed * 131 + n as u64);
            let (a, b) = (apply(n, &gates), apply(n, &fuse(n, &gates)));
            let d = a
                .iter()
                .zip(&b)
                .map(|(x, y)| (x.0 - y.0).powi(2) + (x.1 - y.1).powi(2))
                .sum::<f64>()
                .sqrt();
            assert!(d < 1e-12, "n={n} seed={seed}: {d:e}");
        }
    }
}

fn context(circuit_id: &str, sub_task_id: &str, node_id: &str, slice_id: &str) -> [u64; 4] {
    Dispatch {
        circuit_id,
        sub_task_id,
        node_id,
        slice_id,
    }
    .context()
}

/// Pins the context encoding; the values were computed independently (Python `hashlib`). The
/// third vector's last word is reduced (raw `p + 930599047`), and the fourth has a non-ASCII
/// field whose length counts bytes (8), not characters (4).
#[test]
fn context_known_answer() {
    assert_eq!(
        context("3f2a9c", "sub-7", "12D3KooWExample", "0"),
        [
            2629832246304586780,
            6289402838643317648,
            3984696892480907753,
            15826953888818560288
        ]
    );
    assert_eq!(
        context("", "", "", ""),
        [
            6244185044995144319,
            17249683863875817547,
            190826013191292089,
            6584790768701115510
        ]
    );
    assert_eq!(
        context("c", "s5-54997470", "n", "0"),
        [
            2509611998161888353,
            10023014128191975046,
            27256567443016035,
            930599047
        ]
    );
    assert_eq!(
        context("回路-1", "sub-7", "12D3KooWExample", "0"),
        [
            16226241412038407406,
            11953317444174577628,
            3935241966496295430,
            2834988945403643933
        ]
    );
}

/// The word reduction on its own: words at or above the prime wrap.
#[test]
fn context_words_reduce_modulo_the_prime() {
    let p = <F as p3_field::PrimeField64>::ORDER_U64;
    let mut h = [0xFF; 32];
    assert_eq!(reduce_words(h), [u64::MAX - p; 4]);
    h[..8].copy_from_slice(&p.to_le_bytes());
    h[8..16].copy_from_slice(&(p - 1).to_le_bytes());
    h[16..24].copy_from_slice(&(p + 1).to_le_bytes());
    h[24..].copy_from_slice(&0u64.to_le_bytes());
    assert_eq!(reduce_words(h), [0, p - 1, 1, 0]);
}

/// Every field changes the context, field boundaries are unambiguous, and the words are
/// canonical field elements.
#[test]
fn context_separates_fields() {
    let base = context("c", "s", "n", "0");
    for other in [
        context("d", "s", "n", "0"),
        context("c", "t", "n", "0"),
        context("c", "s", "m", "0"),
        context("c", "s", "n", "1"),
        context("cs", "", "n", "0"),
        context("", "cs", "n", "0"),
        context("c", "s", "n0", ""),
    ] {
        assert_ne!(base, other);
    }
    for f in [base, context("", "", "", "")] {
        assert!(f
            .iter()
            .all(|&x| x < <F as p3_field::PrimeField64>::ORDER_U64));
        statement(f, [0; DIGEST_LEN]).unwrap();
    }
}

/// A proof made for one node's dispatch verifies only for that dispatch; the statement has
/// exactly `STATEMENT_LEN` elements.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn a_proof_is_bound_to_its_dispatch() {
    let l = leaf(Tamper::None);
    let mine = Dispatch {
        circuit_id: "circuit",
        sub_task_id: "sub-1",
        node_id: "node-a",
        slice_id: "0",
    };
    let p = l.prove(mine.context()).unwrap();
    assert_eq!(p.statement.len(), STATEMENT_LEN);
    // The verifier's expected digest, here from honest execution.
    let digest = terminal_digest(&execute(3, &gates()).1);
    l.verify_dispatch(&p.proof, &mine, digest).unwrap();
    for other in [
        Dispatch {
            node_id: "node-b",
            ..mine
        },
        Dispatch {
            sub_task_id: "sub-2",
            ..mine
        },
        Dispatch {
            slice_id: "1",
            ..mine
        },
        Dispatch {
            circuit_id: "other",
            ..mine
        },
    ] {
        assert!(
            l.verify_dispatch(&p.proof, &other, digest).is_err(),
            "{other:?}"
        );
    }
    let mut wrong = digest;
    wrong[0] ^= 1;
    assert!(l.verify_dispatch(&p.proof, &mine, wrong).is_err());
    // Statements of the wrong length are rejected.
    let full = statement(mine.context(), digest).unwrap();
    assert!(l.verify(&p.proof, &full[..STATEMENT_LEN - 1]).is_err());
    let mut longer = full.clone();
    longer.push(F::ZERO);
    assert!(l.verify(&p.proof, &longer).is_err());
}

fn bell_sampling(shots: u32) -> crate::born::Sampling {
    use crate::born::{Measure, Sampling};
    Sampling {
        measures: vec![Measure { qubit: 0, cbit: 0 }, Measure { qubit: 1, cbit: 1 }],
        cbits: 2,
        shots,
    }
}

fn sampling_leaf(tamper: Tamper) -> Leaf {
    let gates = vec![Gate::h(0), Gate::cnot(0, 1), Gate::ry(1, 0.7)];
    build_with_tamper(FRI, 2, gates, Some(bell_sampling(64)), None, tamper).unwrap()
}

/// The sampling leaf proves the counts its native sampling gives, and verifies only for its
/// dispatch, state digest, seed and counts.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn sampling_leaf_proves_its_counts() {
    use crate::born::{counts_digest, sample};
    use crate::leaf::{sampling_statement, SAMPLING_STATEMENT_LEN};
    let gates = vec![Gate::h(0), Gate::cnot(0, 1), Gate::ry(1, 0.7)];
    let l = sampling_leaf(Tamper::None);
    let d = Dispatch {
        circuit_id: "c",
        sub_task_id: "s",
        node_id: "n",
        slice_id: "0",
    };
    let seed = 0xDEAD_BEEF_0123_4567;
    let (p, counts) = l.prove_sampling(d.context(), seed).unwrap();
    assert_eq!(p.statement.len(), SAMPLING_STATEMENT_LEN);
    let fin = execute(2, &gates).1;
    let digest = terminal_digest(&fin);
    assert_eq!(
        counts,
        sample(&fin, &bell_sampling(64), seed).unwrap().counts
    );
    assert_eq!(counts.iter().sum::<u64>(), 64);
    assert_eq!(
        p.statement,
        sampling_statement(d.context(), digest, seed, 64, counts_digest(&counts)).unwrap()
    );
    l.verify_sampling(&p.proof, &d, digest, seed, &counts)
        .unwrap();

    let mut other = counts.clone();
    let k = other.iter().position(|&c| c > 0).unwrap();
    other[k] -= 1;
    other[(k + 1) % 4] += 1;
    assert!(l
        .verify_sampling(&p.proof, &d, digest, seed, &other)
        .is_err());
    // Counts congruent mod p have the same digest, but are not canonical.
    let p_u64 = <F as p3_field::PrimeField64>::ORDER_U64;
    let shifted: Vec<u64> = counts.iter().map(|&c| c + p_u64).collect();
    assert_eq!(counts_digest(&shifted), counts_digest(&counts));
    assert!(l
        .verify_sampling(&p.proof, &d, digest, seed, &shifted)
        .is_err());
    let mut wrapped = counts.clone();
    wrapped[0] += 1;
    wrapped[1] += p_u64 - 1;
    assert!(l
        .verify_sampling(&p.proof, &d, digest, seed, &wrapped)
        .is_err());
    assert!(l
        .verify_sampling(&p.proof, &d, digest, seed ^ 1, &counts)
        .is_err());
    let mut wrong = digest;
    wrong[0] ^= 1;
    assert!(l
        .verify_sampling(&p.proof, &d, wrong, seed, &counts)
        .is_err());
    let other_node = Dispatch { node_id: "m", ..d };
    assert!(l
        .verify_sampling(&p.proof, &other_node, digest, seed, &counts)
        .is_err());
    // The shot count is part of the statement.
    let mut more = p.statement.clone();
    more[STATEMENT_LEN + 2] += F::ONE;
    assert!(l.verify(&p.proof, &more).is_err());
    // A unitary leaf of the same circuit does not accept it.
    let unitary = build_with(FRI, 2, gates).unwrap();
    assert!(unitary
        .verify(&p.proof, &p.statement[..STATEMENT_LEN])
        .is_err());
    assert!(l.prove(d.context()).is_err());
}

/// Forged samplings are rejected even with the statement the forgery exports.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn forged_samplings_are_rejected() {
    for t in [Tamper::CountShift, Tamper::DrawMove] {
        let l = sampling_leaf(t);
        let (p, _) = l.prove_sampling(CTX, 7).unwrap();
        assert!(l.verify(&p.proof, &p.statement).is_err(), "{t:?} accepted");
    }
}

/// Pins the sampling: draws come from the leaf's Poseidon2 under the seed, so a change there
/// changes every count.
#[test]
fn sampling_known_answer() {
    use crate::born::sample;
    let fin = execute(2, &[Gate::h(0), Gate::cnot(0, 1), Gate::ry(1, 0.7)]).1;
    let run = sample(&fin, &bell_sampling(64), 0xDEAD_BEEF_0123_4567).unwrap();
    assert!(run.rejects > 0, "the rejection branch is exercised");
    assert_eq!(run.counts, vec![25, 4, 6, 29]);
}

/// Each shot picks a basis state with probability `p_b / T`: frequencies over many shots
/// match the Born probabilities.
#[test]
fn sampling_follows_born_probabilities() {
    use crate::born::{sample, Measure, Sampling};
    let n = 3;
    let gates = vec![
        Gate::ry(0, 1.1),
        Gate::h(1),
        Gate::cnot(1, 2),
        Gate::rx(2, 0.4),
    ];
    let fin = execute(n, &gates).1;
    let shots = 1 << 16;
    let s = Sampling {
        measures: (0..n).map(|q| Measure { qubit: q, cbit: q }).collect(),
        cbits: n,
        shots,
    };
    let counts = sample(&fin, &s, 99).unwrap().counts;
    let w: Vec<f64> = fin
        .iter()
        .map(|&(re, im)| (re as f64).powi(2) + (im as f64).powi(2))
        .collect();
    let total: f64 = w.iter().sum();
    for (b, &c) in counts.iter().enumerate() {
        let p = w[b] / total;
        let sd = (shots as f64 * p * (1.0 - p)).sqrt();
        let dev = (c as f64 - shots as f64 * p).abs();
        assert!(
            dev <= 5.0 * sd + 1.0,
            "basis {b}: {c} vs {:.1}",
            shots as f64 * p
        );
    }
}

/// Registers: a later measure into the same cbit wins, unmeasured cbits stay 0, and
/// unmeasured qubits are marginalized.
#[test]
fn sampling_outcomes_follow_the_measurements() {
    use crate::born::{Measure, Sampling};
    let s = Sampling {
        measures: vec![
            Measure { qubit: 0, cbit: 2 },
            Measure { qubit: 2, cbit: 0 },
            Measure { qubit: 1, cbit: 0 },
        ],
        cbits: 3,
        shots: 1,
    };
    assert_eq!(s.outcome(0b001), 0b100);
    assert_eq!(s.outcome(0b100), 0b000);
    assert_eq!(s.outcome(0b010), 0b001);
    assert_eq!(s.outcome(0b111), 0b101);
    assert_eq!(s.counts_len(), 8);
    let one = Sampling {
        measures: vec![Measure { qubit: 0, cbit: 0 }],
        cbits: 1,
        shots: 1,
    };
    assert_eq!(one.counts_len(), 4);
    assert!(build_with_tamper(
        FRI,
        3,
        vec![Gate::h(0)],
        Some(one.clone()),
        None,
        Tamper::None
    )
    .is_ok());
    for bad in [
        Sampling {
            measures: vec![],
            ..one.clone()
        },
        Sampling {
            shots: 0,
            ..one.clone()
        },
        Sampling {
            shots: (1 << 16) + 1,
            ..one.clone()
        },
        Sampling {
            cbits: 0,
            ..one.clone()
        },
        Sampling {
            cbits: 17,
            ..one.clone()
        },
        Sampling {
            measures: vec![Measure { qubit: 3, cbit: 0 }],
            ..one.clone()
        },
        Sampling {
            measures: vec![Measure { qubit: 0, cbit: 1 }],
            ..one.clone()
        },
    ] {
        assert!(
            build_with_tamper(
                FRI,
                3,
                vec![Gate::h(0)],
                Some(bad.clone()),
                None,
                Tamper::None
            )
            .is_err(),
            "{bad:?}"
        );
    }
}

/// Small sampling leaves prove in debug builds too, where `prove` checks every constraint: one
/// qubit (a single counts block for one cbit), and four qubits with one measured.
#[test]
fn small_sampling_leaves_satisfy_their_constraints() {
    use crate::born::{counts_digest, Measure, Sampling};
    use crate::leaf::sampling_statement;
    let cases = [
        (
            1,
            vec![Gate::ry(0, 0.9)],
            vec![Measure { qubit: 0, cbit: 0 }],
            1,
        ),
        (
            4,
            vec![Gate::h(0), Gate::cnot(0, 3), Gate::rz(3, 0.3), Gate::h(2)],
            vec![Measure { qubit: 3, cbit: 1 }],
            2,
        ),
        // Eight counts: two sponge blocks.
        (
            3,
            vec![Gate::h(0), Gate::h(1), Gate::ry(2, 1.1)],
            vec![
                Measure { qubit: 0, cbit: 0 },
                Measure { qubit: 1, cbit: 1 },
                Measure { qubit: 2, cbit: 2 },
            ],
            3,
        ),
    ];
    for (n, gates, measures, cbits) in cases {
        let s = Sampling {
            measures,
            cbits,
            shots: 5,
        };
        let l = build_with_tamper(FRI, n, gates.clone(), Some(s), None, Tamper::None).unwrap();
        let (p, counts) = l.prove_sampling(CTX, 3).unwrap();
        let digest = terminal_digest(&execute(n, &gates).1);
        let want = sampling_statement(CTX, digest, 3, 5, counts_digest(&counts)).unwrap();
        l.verify(&p.proof, &want).unwrap();
    }
}

/// Recursion takes a sampling leaf like any other: the layer verifies against the 15-element
/// statement.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn recursion_over_a_sampling_leaf() {
    let l = sampling_leaf(Tamper::None);
    let (p, _) = l.prove_sampling(CTX, 11).unwrap();
    let layer = Layer::over_leaf(&l, &p).unwrap();
    let r = layer.prove(&p.proof, &p.statement).unwrap();
    verify(&layer.verifier(), &r.proof, &p.statement).unwrap();
    let mut other = p.statement.clone();
    *other.last_mut().unwrap() += F::ONE;
    assert!(verify(&layer.verifier(), &r.proof, &other).is_err());
}

/// A verifier from `build_verifier` (coset-by-coset commitment, no proving data) accepts the
/// proofs of the leaf `build` gives and nothing the leaf's own verifier rejects.
#[test]
fn build_verifier_verifies_leaf_proofs() {
    use crate::born::{Measure, Sampling};
    use crate::leaf::{build_sampling, build_verifier};
    let level = SecurityLevel::Low;
    let g = gates();
    let l = build(level, 3, g.clone()).unwrap();
    let v = build_verifier(level, 3, g.clone(), None).unwrap();
    let p = l.prove(CTX).unwrap();
    let digest = terminal_digest(&execute(3, &g).1);
    v.verify(&p.proof, &statement(CTX, digest).unwrap())
        .unwrap();
    // A proof's bytes read as the verifier's config type and write back the same, so both
    // verifiers take the same bytes.
    let bytes = crate::leaf::encode_proof(&p.proof);
    let as_verify: p3_circuit_prover::BatchStarkProof<crate::verify_cfg::VerifyCfg> =
        crate::leaf::decode(&bytes).unwrap();
    assert_eq!(postcard::to_allocvec(&as_verify).unwrap(), bytes);
    v.verify(bytes.as_slice(), &statement(CTX, digest).unwrap())
        .unwrap();
    l.verify(bytes.as_slice(), &statement(CTX, digest).unwrap())
        .unwrap();
    assert!(v.verify(&bytes[1..], &p.statement).is_err());
    let mut wrong = digest;
    wrong[0] ^= 1;
    assert!(v.verify(&p.proof, &statement(CTX, wrong).unwrap()).is_err());
    // Another circuit's or another tier's verifier rejects it.
    let mut other = g.clone();
    other.push(Gate::h(1));
    let ov = build_verifier(level, 3, other, None).unwrap();
    assert!(ov.verify(&p.proof, &p.statement).is_err());
    let uv = build_verifier(SecurityLevel::Ultra, 3, g.clone(), None).unwrap();
    assert!(uv.verify(&p.proof, &p.statement).is_err());

    let s = Sampling {
        measures: vec![Measure { qubit: 0, cbit: 0 }, Measure { qubit: 2, cbit: 1 }],
        cbits: 2,
        shots: 100,
    };
    let sl = build_sampling(level, 3, g.clone(), s.clone()).unwrap();
    let sv = build_verifier(level, 3, g, Some(s)).unwrap();
    let d = Dispatch {
        circuit_id: "c",
        sub_task_id: "s",
        node_id: "n",
        slice_id: "",
    };
    let (sp, counts) = sl.prove_sampling(d.context(), 9).unwrap();
    sv.verify_sampling(&sp.proof, &d, digest, 9, &counts)
        .unwrap();
    assert!(sv
        .verify_sampling(&sp.proof, &d, digest, 10, &counts)
        .is_err());
}

/// A root over one sampling leaf is that leaf's layer, and verifies only against the leaf's
/// expected statement.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn a_root_over_one_leaf_binds_its_statement() {
    use crate::root::{decode_root, encode_root, prove_root_with, verify_root_with};
    let l = sampling_leaf(Tamper::None);
    let (p, _) = l.prove_sampling(CTX, 5).unwrap();
    let (root, st) = prove_root_with(&[(&l, &p)], FRI).unwrap();
    assert_eq!(root.proofs.len(), 1);
    assert_eq!(st, p.statement);
    let root = decode_root(&encode_root(&root)).unwrap();
    verify_root_with(&[(&l, &p)], &root, FRI).unwrap();

    let mut wrong = LeafProof {
        proof: crate::leaf::decode_proof(&crate::leaf::encode_proof(&p.proof)).unwrap(),
        statement: p.statement.clone(),
    };
    wrong.statement[STATEMENT_LEN] += F::ONE;
    assert!(verify_root_with(&[(&l, &wrong)], &root, FRI).is_err());
    let mut bytes = encode_root(&root);
    bytes.push(0);
    assert!(decode_root(&bytes).is_err());
}

/// Three leaves: two layers aggregate, the third is carried up, and the root verifies against
/// the statements in leaf order only.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn a_root_over_three_leaves_keeps_their_order() {
    use crate::root::{prove_root_with, root_statement, verify_root_with, RootProof};
    let l = leaf(Tamper::None);
    let ps: Vec<LeafProof> = (0..3u64)
        .map(|i| l.prove([i, i + 1, i + 2, i + 3]).unwrap())
        .collect();
    let leaves: Vec<_> = ps.iter().map(|p| (&l, p)).collect();
    let (root, st) = prove_root_with(&leaves, FRI).unwrap();
    assert_eq!(root.proofs.len(), 5, "3 layers, then 2 aggregations");
    let statements: Vec<_> = ps.iter().map(|p| p.statement.clone()).collect();
    assert_eq!(st, root_statement(&statements));
    verify_root_with(&leaves, &root, FRI).unwrap();

    let swapped = [leaves[1], leaves[0], leaves[2]];
    assert!(verify_root_with(&swapped, &root, FRI).is_err());
    assert!(verify_root_with(&leaves[..2], &root, FRI).is_err());
    let short = RootProof {
        proofs: root.proofs[..4].to_vec(),
    };
    assert!(verify_root_with(&leaves, &short, FRI).is_err());
    // An intermediate proof swapped for another level's fails where it is checked.
    let mut moved = RootProof {
        proofs: root.proofs.clone(),
    };
    moved.proofs.swap(0, 1);
    assert!(verify_root_with(&leaves, &moved, FRI).is_err());
}

/// A small f64 state vector for checking [`crate::wire::parse_leaf`] against the circuit it
/// rewrites: `(re, im)` amplitudes, qubit `q` is bit `q` of the index.
type Sv = Vec<(f64, f64)>;

fn apply_f64(st: &mut Sv, g: &Gate) {
    let mul = |a: (f64, f64), b: (f64, f64)| (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0);
    let add = |a: (f64, f64), b: (f64, f64)| (a.0 + b.0, a.1 + b.1);
    let t = 1usize << g.target;
    for i in 0..st.len() {
        if i & t != 0 || g.controls.iter().any(|&c| i >> c & 1 == 0) {
            continue;
        }
        let (a0, a1) = (st[i], st[i | t]);
        st[i] = add(mul(g.f[0], a0), mul(g.f[1], a1));
        st[i | t] = add(mul(g.f[2], a0), mul(g.f[3], a1));
    }
}

/// The exact distribution of the classical register of a dynamic circuit, by following every
/// measurement branch: what wqc-core samples shot by shot.
fn branch_distribution(json: &str, n: usize, cbits: usize) -> Vec<f64> {
    let wire: Vec<serde_json::Value> = serde_json::from_str(json).unwrap();
    let one = |g: &serde_json::Value| {
        crate::wire::parse_circuit(&format!("[{g}]")).unwrap().gates[0].clone()
    };
    let mut start = vec![(0.0, 0.0); 1 << n];
    start[0] = (1.0, 0.0);
    // (weight, normalized state, register)
    let mut branches = vec![(1.0f64, start, 0usize)];
    let split = |branches: Vec<(f64, Sv, usize)>, q: usize| {
        let mut out = Vec::new();
        for (w, st, reg) in branches {
            for bit in 0..2 {
                let p: f64 = st
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| i >> q & 1 == bit)
                    .map(|(_, a)| a.0 * a.0 + a.1 * a.1)
                    .sum();
                if p < 1e-15 {
                    continue;
                }
                let s = p.sqrt();
                let next: Sv = st
                    .iter()
                    .enumerate()
                    .map(|(i, a)| {
                        if i >> q & 1 == bit {
                            (a.0 / s, a.1 / s)
                        } else {
                            (0.0, 0.0)
                        }
                    })
                    .collect();
                out.push((w * p, next, reg, bit));
            }
        }
        out
    };
    for g in &wire {
        let p = &g["params"];
        match g["type"].as_str().unwrap() {
            "MEASURE" => {
                let (q, c) = (
                    p["qubit"].as_u64().unwrap() as usize,
                    p["cbit"].as_u64().unwrap() as usize,
                );
                branches = split(branches, q)
                    .into_iter()
                    .map(|(w, st, reg, bit)| (w, st, (reg & !(1 << c)) | (bit << c)))
                    .collect();
            }
            "RESET" => {
                let q = p.as_u64().unwrap() as usize;
                branches = split(branches, q)
                    .into_iter()
                    .map(|(w, mut st, reg, bit)| {
                        if bit == 1 {
                            apply_f64(&mut st, &Gate::x(q));
                        }
                        (w, st, reg)
                    })
                    .collect();
            }
            "IF" => {
                let (c, v) = (
                    p["cbit"].as_u64().unwrap() as usize,
                    p["value"].as_u64().unwrap() as usize,
                );
                let u = one(&p["gate"]);
                for (_, st, reg) in branches.iter_mut() {
                    if *reg >> c & 1 == v {
                        apply_f64(st, &u);
                    }
                }
            }
            _ => {
                let u = one(g);
                for (_, st, _) in branches.iter_mut() {
                    apply_f64(st, &u);
                }
            }
        }
    }
    let mut dist = vec![0.0; 1 << cbits];
    for (w, _, reg) in branches {
        dist[reg] += w;
    }
    dist
}

/// The register distribution of [`crate::wire::parse_leaf`]'s unitary circuit and terminal
/// measurements.
fn leaf_distribution(json: &str, n: usize, cbits: usize) -> (usize, Vec<f64>) {
    let c = crate::wire::parse_leaf(json, n).unwrap();
    let mut st = vec![(0.0, 0.0); 1 << c.qubits];
    st[0] = (1.0, 0.0);
    for g in &c.gates {
        apply_f64(&mut st, g);
    }
    let sampling = crate::born::Sampling {
        measures: c.measures,
        cbits,
        shots: 1,
    };
    let mut dist = vec![0.0; 1 << cbits];
    for (b, a) in st.iter().enumerate() {
        dist[sampling.outcome(b)] += a.0 * a.0 + a.1 * a.1;
    }
    (c.qubits, dist)
}

/// A random dynamic circuit as wqc-core accepts it: no gate on a measured qubit until its
/// RESET, IF gates of one qubit or CNOT / CZ.
fn random_dynamic(n: usize, cbits: usize, count: usize, seed: u64) -> String {
    let mut s = seed | 1;
    let mut next = move |m: usize| {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        (s % m as u64) as usize
    };
    let mut measured = vec![false; n];
    let mut out = Vec::new();
    for _ in 0..count {
        let free: Vec<usize> = (0..n).filter(|&q| !measured[q]).collect();
        let unitary = |next: &mut dyn FnMut(usize) -> usize| -> Option<String> {
            if free.is_empty() {
                return None;
            }
            let t = free[next(free.len())];
            let c = free[next(free.len())];
            let th = (next(10_000) as f64 / 10_000.0 - 0.5) * std::f64::consts::TAU;
            Some(match next(8) {
                0 => format!(r#"{{"type":"H","params":{t}}}"#),
                1 => format!(r#"{{"type":"X","params":{t}}}"#),
                2 => format!(r#"{{"type":"T","params":{t}}}"#),
                3 => format!(r#"{{"type":"RY","params":[{t},{th}]}}"#),
                4 => format!(r#"{{"type":"RX","params":[{t},{th}]}}"#),
                5 if c != t => format!(r#"{{"type":"CNOT","params":[{c},{t}]}}"#),
                6 if c != t => format!(r#"{{"type":"CZ","params":[{c},{t}]}}"#),
                _ => format!(r#"{{"type":"S","params":{t}}}"#),
            })
        };
        match next(10) {
            0 | 1 => {
                let q = next(n);
                measured[q] = true;
                out.push(format!(
                    r#"{{"type":"MEASURE","params":{{"qubit":{q},"cbit":{}}}}}"#,
                    next(cbits)
                ));
            }
            2 => {
                let q = next(n);
                measured[q] = false;
                out.push(format!(r#"{{"type":"RESET","params":{q}}}"#));
            }
            3 | 4 => {
                if let Some(u) = unitary(&mut next) {
                    out.push(format!(
                        r#"{{"type":"IF","params":{{"cbit":{},"value":{},"gate":{u}}}}}"#,
                        next(cbits),
                        next(2)
                    ));
                }
            }
            _ => {
                if let Some(u) = unitary(&mut next) {
                    out.push(u);
                }
            }
        }
    }
    for (q, &m) in measured.iter().enumerate().take(cbits) {
        if !m {
            out.push(format!(
                r#"{{"type":"MEASURE","params":{{"qubit":{q},"cbit":{q}}}}}"#
            ));
        }
    }
    format!("[{}]", out.join(","))
}

/// Deferring the measurements gives the register the distribution that following every
/// measurement branch gives.
#[test]
fn parse_leaf_keeps_the_register_distribution() {
    let mut checked = 0;
    for seed in 1..400u64 {
        let n = 1 + (seed % 4) as usize;
        let cbits = 1 + (seed % 3) as usize;
        let json = random_dynamic(n, cbits, 12, seed * 104_729);
        let (qubits, got) = leaf_distribution(&json, n, cbits);
        if qubits > 10 {
            continue;
        }
        let want = branch_distribution(&json, n, cbits);
        for (r, (g, w)) in got.iter().zip(&want).enumerate() {
            assert!((g - w).abs() < 1e-9, "{json}: register {r}: {g} vs {w}");
        }
        checked += 1;
    }
    assert!(checked > 300, "{checked} circuits checked");
}

/// The rewriting rules, gate by gate.
#[test]
fn parse_leaf_rewrites_mid_circuit_gates() {
    use crate::born::Measure;
    use crate::wire::{parse_circuit, parse_leaf};
    // A terminal circuit is read as parse_circuit reads it.
    let terminal = r#"[{"type":"H","params":0},{"type":"MEASURE","params":{"qubit":0,"cbit":1}},
        {"type":"MEASURE","params":{"qubit":0,"cbit":0}}]"#;
    let (a, b) = (
        parse_leaf(terminal, 2).unwrap(),
        parse_circuit(terminal).unwrap(),
    );
    assert_eq!(a.qubits, 2);
    assert_eq!(execute(2, &a.gates).1, execute(2, &b.gates).1);
    assert_eq!(a.measures, b.measures);

    // keepalive's sample_mid: the IF becomes a CNOT and needs no ancilla.
    let mid = r#"[{"type":"H","params":0},{"type":"MEASURE","params":{"qubit":0,"cbit":0}},
        {"type":"IF","params":{"cbit":0,"value":1,"gate":{"type":"X","params":2}}},
        {"type":"MEASURE","params":{"qubit":2,"cbit":1}}]"#;
    let c = parse_leaf(mid, 3).unwrap();
    assert_eq!(c.qubits, 3);
    assert_eq!(
        execute(3, &c.gates).1,
        execute(3, &[Gate::h(0), Gate::cnot(0, 2)]).1
    );
    assert_eq!(
        c.measures,
        [Measure { qubit: 0, cbit: 0 }, Measure { qubit: 2, cbit: 1 }]
    );

    // value 0 wraps the control in X; a never-measured cbit is 0.
    let zero = r#"[{"type":"H","params":0},{"type":"MEASURE","params":{"qubit":0,"cbit":0}},
        {"type":"IF","params":{"cbit":0,"value":0,"gate":{"type":"X","params":1}}},
        {"type":"IF","params":{"cbit":1,"value":0,"gate":{"type":"H","params":2}}},
        {"type":"IF","params":{"cbit":1,"value":1,"gate":{"type":"X","params":2}}},
        {"type":"MEASURE","params":{"qubit":1,"cbit":1}}]"#;
    let c = parse_leaf(zero, 3).unwrap();
    let want = [
        Gate::h(0),
        Gate::x(0),
        Gate::cnot(0, 1),
        Gate::x(0),
        Gate::h(2),
    ];
    assert_eq!(execute(3, &c.gates).1, execute(3, &want).1);

    // RESET of a fresh qubit is free; of a used one, it takes an ancilla that keeps the cbit.
    let reset = r#"[{"type":"RESET","params":1},{"type":"H","params":0},
        {"type":"MEASURE","params":{"qubit":0,"cbit":0}},{"type":"RESET","params":0},
        {"type":"RESET","params":0},{"type":"H","params":0},
        {"type":"MEASURE","params":{"qubit":0,"cbit":1}}]"#;
    let c = parse_leaf(reset, 2).unwrap();
    assert_eq!(c.qubits, 3);
    assert_eq!(
        c.measures,
        [Measure { qubit: 2, cbit: 0 }, Measure { qubit: 0, cbit: 1 }]
    );

    // An IF of CNOT or CZ gains the cbit's holder as a second control (a Toffoli, or a
    // doubly controlled Z), between X for value 0.
    let two = r#"[{"type":"H","params":0},{"type":"H","params":1},
        {"type":"MEASURE","params":{"qubit":0,"cbit":0}},
        {"type":"IF","params":{"cbit":0,"value":1,"gate":{"type":"CNOT","params":[1,2]}}},
        {"type":"IF","params":{"cbit":0,"value":0,"gate":{"type":"CZ","params":[1,2]}}},
        {"type":"MEASURE","params":{"qubit":2,"cbit":1}}]"#;
    let c = parse_leaf(two, 3).unwrap();
    assert_eq!(c.qubits, 3);
    let mut ccz = Gate::cz(1, 2);
    ccz.controls.push(0);
    let want = [
        Gate::h(0),
        Gate::h(1),
        Gate::ccnot(1, 0, 2),
        Gate::x(0),
        ccz,
        Gate::x(0),
    ];
    assert_eq!(c.gates.len(), want.len());
    for (g, w) in c.gates.iter().zip(&want) {
        assert_eq!((g.target, &g.controls, g.m), (w.target, &w.controls, w.m));
    }

    for bad in [
        // a gate, or an IF's gate, on a measured qubit before its RESET
        r#"[{"type":"MEASURE","params":{"qubit":0,"cbit":0}},{"type":"H","params":0}]"#,
        r#"[{"type":"MEASURE","params":{"qubit":0,"cbit":0}},
            {"type":"IF","params":{"cbit":0,"value":1,"gate":{"type":"X","params":0}}}]"#,
        r#"[{"type":"MEASURE","params":{"qubit":0,"cbit":0}},
            {"type":"CNOT","params":[1,0]}]"#,
        // IF value, IF gate kinds
        r#"[{"type":"IF","params":{"cbit":0,"value":2,"gate":{"type":"X","params":0}}}]"#,
        r#"[{"type":"IF","params":{"cbit":0,"value":1,"gate":{"type":"CCNOT","params":[0,1,2]}}}]"#,
        r#"[{"type":"IF","params":{"cbit":0,"value":1,"gate":{"type":"RESET","params":0}}}]"#,
        r#"[{"type":"IF","params":{"cbit":0,"value":1,"gate":{"type":"MEASURE","params":{"qubit":0,"cbit":0}}}}]"#,
        // qubits outside the register
        r#"[{"type":"RESET","params":3}]"#,
        r#"[{"type":"RESET","params":0},{"type":"H","params":5}]"#,
    ] {
        assert!(parse_leaf(bad, 3).is_err(), "{bad}");
    }
}

/// A rewritten mid-circuit circuit proves and verifies as a sampling leaf.
#[test]
fn mid_circuit_sampling_leaf_proves() {
    use crate::born::Sampling;
    use crate::leaf::build_sampling;
    let json = r#"[{"type":"RY","params":[0,0.9]},{"type":"MEASURE","params":{"qubit":0,"cbit":0}},
        {"type":"IF","params":{"cbit":0,"value":1,"gate":{"type":"RY","params":[1,0.4]}}},
        {"type":"RESET","params":0},{"type":"H","params":0},
        {"type":"MEASURE","params":{"qubit":0,"cbit":1}},{"type":"MEASURE","params":{"qubit":1,"cbit":2}}]"#;
    let c = crate::wire::parse_leaf(json, 2).unwrap();
    assert_eq!(c.qubits, 3);
    let sampling = Sampling {
        measures: c.measures,
        cbits: 3,
        shots: 128,
    };
    let l = build_sampling(SecurityLevel::Low, c.qubits, c.gates, sampling).unwrap();
    let d = Dispatch {
        circuit_id: "c",
        sub_task_id: "s",
        node_id: "n",
        slice_id: "0",
    };
    let (p, counts) = l.prove_sampling(d.context(), 9).unwrap();
    let digest: [u64; DIGEST_LEN] =
        std::array::from_fn(|i| p3_field::PrimeField64::as_canonical_u64(&p.statement[4 + i]));
    l.verify_sampling(&p.proof, &d, digest, 9, &counts).unwrap();
    assert_eq!(counts.iter().sum::<u64>(), 128);
}

/// `⟨ψ|P|ψ⟩` in f64, as the reference for the integer version: `conj(ψ_{P(i)}) · phase_i · ψ_i`.
fn pauli_reference(fin: &[C], label: &str) -> f64 {
    let n = label.len();
    let (mut re, mut _im) = (0.0f64, 0.0f64);
    for i in 0..fin.len() {
        let mut j = i;
        let (mut pr, mut pi) = (1.0f64, 0.0f64);
        for q in 0..n {
            let ch = label.as_bytes()[n - 1 - q];
            let bit = (i >> q) & 1;
            match ch {
                b'Z' if bit == 1 => {
                    pr = -pr;
                    pi = -pi;
                }
                b'X' => j ^= 1 << q,
                b'Y' => {
                    j ^= 1 << q;
                    let s = if bit == 0 { 1.0 } else { -1.0 };
                    (pr, pi) = (-pi * s, pr * s);
                }
                _ => {}
            }
        }
        let a = (fin[i].0 as f64 / S as f64, fin[i].1 as f64 / S as f64);
        let b = (fin[j].0 as f64 / S as f64, fin[j].1 as f64 / S as f64);
        // conj(b) · phase · a
        let (cr, ci) = (b.0 * pr + b.1 * pi, b.0 * pi - b.1 * pr);
        re += cr * a.0 - ci * a.1;
        _im += cr * a.1 + ci * a.0;
    }
    re
}

/// The integer expectation matches the f64 reference, and known states give known values
/// (Y on |+i⟩ is +1).
#[test]
fn outputs_follow_core_expectations() {
    use crate::outputs::{amplitude_zero, observable, pauli_expectation, Coeff, PauliTerm};
    let near = |a: f64, b: f64| (a - b).abs() < 1e-6;
    let zero = execute(1, &[]).1;
    assert_eq!(pauli_expectation(&zero, 1, "Z").unwrap(), 1.0);
    assert_eq!(amplitude_zero(&zero), (1.0, 0.0));
    let plus = execute(1, &[Gate::h(0)]).1;
    assert!(near(pauli_expectation(&plus, 1, "X").unwrap(), 1.0));
    assert!(near(pauli_expectation(&plus, 1, "Z").unwrap(), 0.0));
    let plus_i = execute(1, &[Gate::h(0), Gate::s(0)]).1;
    assert!(near(pauli_expectation(&plus_i, 1, "Y").unwrap(), 1.0));
    let bell = execute(2, &[Gate::h(0), Gate::cnot(0, 1)]).1;
    assert!(near(pauli_expectation(&bell, 2, "ZZ").unwrap(), 1.0));
    assert!(near(pauli_expectation(&bell, 2, "ZI").unwrap(), 0.0));
    let (r, i) = observable(
        &bell,
        2,
        &[
            PauliTerm {
                label: "ZZ".into(),
                coeff: Coeff {
                    real: 0.5,
                    imag: 0.0,
                },
            },
            PauliTerm {
                label: "XX".into(),
                coeff: Coeff {
                    real: 0.25,
                    imag: 1.0,
                },
            },
        ],
    )
    .unwrap();
    assert_eq!((r, i), (0.75, 1.0));
    assert!(pauli_expectation(&bell, 2, "Z").is_err());
    assert!(pauli_expectation(&bell, 2, "ZQ").is_err());
    assert!(observable(&bell, 2, &[]).is_err());

    for seed in 1..40u64 {
        let n = 1 + (seed % 5) as usize;
        let fin = execute(n, &random_circuit(n, 30, seed * 7 + 3)).1;
        for label_seed in 0..6u64 {
            let label: String = (0..n)
                .map(|q| b"IXYZ"[((seed + label_seed * 13 + q as u64 * 5) % 4) as usize] as char)
                .collect();
            let got = pauli_expectation(&fin, n, &label).unwrap();
            let want = pauli_reference(&fin, &label);
            assert!((got - want).abs() < 1e-9, "{label}: {got} vs {want}");
        }
    }
}

/// The published state round-trips and must hash to the proved digest.
#[test]
fn state_check_needs_the_proved_digest() {
    use crate::outputs::{check_state, decode_state, encode_state};
    let fin = execute(3, &gates()).1;
    let bytes = encode_state(&fin);
    assert_eq!(bytes.len(), 16 << 3);
    assert_eq!(decode_state(&bytes, 3).unwrap(), fin);
    let digest = terminal_digest(&fin);
    assert_eq!(check_state(&bytes, 3, digest).unwrap(), fin);
    let mut other = bytes.clone();
    other[0] ^= 1;
    assert!(check_state(&other, 3, digest).is_err());
    assert!(check_state(&bytes[..bytes.len() - 16], 3, digest).is_err());
    assert!(decode_state(&bytes, 4).is_err());
    assert!(decode_state(&[], 0).is_err());
}

/// An observable sums its terms in order with complex coefficients and rounds once: the value
/// is `snap(Σ re_k·e_k)`, `snap(Σ im_k·e_k)` over the single-term expectations, as wqc-core
/// accumulates them.
#[test]
fn observable_sums_terms_in_order_then_snaps() {
    use crate::outputs::{check_terms, observable, pauli_expectation, snap, Coeff, PauliTerm};
    let term = |label: &str, real: f64, imag: f64| PauliTerm {
        label: label.into(),
        coeff: Coeff { real, imag },
    };
    for seed in 1..20u64 {
        let fin = execute(2, &random_circuit(2, 20, seed * 11 + 1)).1;
        let terms = [
            term("ZZ", 0.3, -1.25),
            term("XI", -0.7, 0.5),
            term("IY", 1e-7, 2.0),
        ];
        let (mut re, mut im) = (0.0f64, 0.0f64);
        for t in &terms {
            let e = pauli_expectation(&fin, 2, &t.label).unwrap();
            re += t.coeff.real * e;
            im += t.coeff.imag * e;
        }
        assert_eq!(observable(&fin, 2, &terms).unwrap(), (snap(re), snap(im)));
    }
    assert!(check_terms(2, &[term("ZZ", 1.0, 0.0)]).is_ok());
    assert!(check_terms(2, &[]).is_err());
    assert!(check_terms(2, &[term("Z", 1.0, 0.0)]).is_err());
    assert!(check_terms(2, &[term("ZA", 1.0, 0.0)]).is_err());
}

/// The SNARK's Poseidon2, written out step by step, is the recursion's permutation.
#[test]
fn snark_poseidon2_reference_matches_the_recursion_permutation() {
    use crate::snark::{poseidon2_constants, poseidon2_reference};
    use p3_symmetric::Permutation;
    let c = poseidon2_constants();
    let perm = p3_recursion::builtin_config::fixed_goldilocks_poseidon2_8();
    for seed in 0..20u64 {
        let mut s: [F; 8] = core::array::from_fn(|i| {
            F::from_u64(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ (i as u64) << 61)
        });
        let mut r = s;
        perm.permute_mut(&mut s);
        poseidon2_reference(&c, &mut r);
        assert_eq!(s, r);
    }
}

/// A challenger chain start must have capacity `(absorb, 0, 0, 0)`: a one-row stream with no
/// slots isolates the rule (wqc-snark-wrap tests the same stream).
#[test]
fn snark_check_pins_a_challenger_chain_start() {
    use crate::snark::{check, Poseidon2Row, SnarkCircuit, SnarkWitness, FORMAT_VERSION};
    let row = Poseidon2Row {
        new_start: true,
        merkle: false,
        challenger: true,
        absorb: 4,
        inputs: [None; 4],
        outputs: [None; 2],
        bit: None,
    };
    let c = SnarkCircuit {
        version: FORMAT_VERSION,
        witness_count: 0,
        exposed: vec![],
        fixed: vec![],
        consts: vec![],
        publics: vec![],
        alu: vec![],
        recompose: vec![],
        poseidon2: vec![vec![row]],
    };
    let w = |capacity: [u64; 4]| SnarkWitness {
        version: FORMAT_VERSION,
        w: vec![],
        poseidon2_inputs: vec![vec![[
            1,
            2,
            3,
            4,
            capacity[0],
            capacity[1],
            capacity[2],
            capacity[3],
        ]]],
        poseidon2_bits: vec![vec![false]],
    };
    check(&c, &w([4, 0, 0, 0]), &[]).unwrap();
    for bad in [[3, 0, 0, 0], [4, 1, 0, 0], [4, 0, 0, 9], [0, 0, 0, 0]] {
        assert!(check(&c, &w(bad), &[]).is_err(), "{bad:?}");
    }
}

/// Wraps the root over `leaves` at the production parameters; returns the root's verifier and
/// proof, the wrap proof and its verified top.
fn wrapped(
    leaves: &[(&Leaf, &LeafProof)],
) -> (
    p3_circuit_prover::batch_stark_prover::CircuitVerifier<crate::Cfg>,
    RecursionProof,
    crate::wrap::WrapProof,
    crate::wrap::Wrapped,
) {
    use crate::root::{prove_root, verified_root};
    use crate::wrap::{prove_wrap, verify_wrap};
    let (root, _) = prove_root(leaves).unwrap();
    let (rv, rp) = verified_root(leaves, &root).unwrap();
    let (wrap, top) = prove_wrap(rv.clone(), &rp).unwrap();
    let checked = verify_wrap(rv.clone(), &rp, &wrap).unwrap();
    assert_eq!(checked.proof.statement, top.proof.statement);
    (rv, rp, wrap, top)
}

/// Two tasks with different leaves, tiers and trees wrap to the same SNARK circuit (the top
/// commitment included, as constants), whose constraints their witnesses meet; the only public
/// input is the wrap digest, and any change to it, a slot or a Poseidon2 input is caught.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn the_wrap_reaches_one_snark_circuit() {
    use crate::snark::{check, snark_inputs};
    use crate::wrap::{snark_public_inputs, top_commitment, verify_wrap};
    let small = build(SecurityLevel::Low, 3, gates()).unwrap();
    let p = small.prove(CTX).unwrap();
    let (rv1, rp1, wrap1, top1) = wrapped(&[(&small, &p)]);
    let big = build(SecurityLevel::Ultra, 4, random_circuit(4, 12, 3)).unwrap();
    let ps: Vec<LeafProof> = (0..3u64)
        .map(|i| big.prove([i, 7, 7, 7]).unwrap())
        .collect();
    let leaves: Vec<_> = ps.iter().map(|p| (&big, p)).collect();
    let (rv2, rp2, wrap2, top2) = wrapped(&leaves);

    let (c1, w1) = snark_inputs(&top1).unwrap();
    let (c2, w2) = snark_inputs(&top2).unwrap();
    assert!(c1 == c2, "both tasks wrap to the same SNARK circuit");
    assert_eq!(top_commitment(&top1).unwrap(), crate::wrap::TOP_COMMITMENT);
    assert_eq!(top_commitment(&top2).unwrap(), crate::wrap::TOP_COMMITMENT);
    for (rv, rp, wrap, top, w) in [
        (&rv1, &rp1, &wrap1, &top1, &w1),
        (&rv2, &rp2, &wrap2, &top2, &w2),
    ] {
        let public = snark_public_inputs(top);
        assert_eq!(public.len(), 4);
        assert_eq!(public, w.exposed(&c1).unwrap());
        let checked = verify_wrap(rv.clone(), rp, wrap).unwrap();
        assert_eq!(public, snark_public_inputs(&checked));
        check(&c1, w, &public).unwrap();
    }
    assert_ne!(snark_public_inputs(&top1), snark_public_inputs(&top2));

    let public = snark_public_inputs(&top1);
    let mut bad = public.clone();
    bad[0] ^= 1;
    assert!(check(&c1, &w1, &bad).is_err());
    let mut fixed = c1.clone();
    fixed.fixed[3].1 ^= 1;
    assert!(
        check(&fixed, &w1, &public).is_err(),
        "another top commitment"
    );
    let mut bad = w1.clone();
    let o = c1.alu[c1.alu.len() / 2].out as usize;
    bad.w[o][1] = (bad.w[o][1] + 1) % F::ORDER_U64;
    assert!(check(&c1, &bad, &public).is_err());
    let mut bad = w1.clone();
    bad.poseidon2_inputs[1][3][2] ^= 1;
    assert!(check(&c1, &bad, &public).is_err());
    let mut bad = w1.clone();
    bad.poseidon2_inputs[0][10][7] ^= 1;
    assert!(check(&c1, &bad, &public).is_err());
}

/// The digest binds the root's statement and its relation: another statement, or a root of
/// another circuit, gives another digest, and the wrap fails against a wrong statement.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn the_wrap_binds_the_root() {
    use crate::wrap::{statement_digest, verify_wrap};
    let l = build(SecurityLevel::Low, 3, gates()).unwrap();
    let p = l.prove(CTX).unwrap();
    let (rv, rp, wrap, _) = wrapped(&[(&l, &p)]);
    let mut other = rp.statement.clone();
    other[0] += F::ONE;
    assert_ne!(
        statement_digest(&rv, &rp.statement).unwrap(),
        statement_digest(&rv, &other).unwrap()
    );
    let wrong = RecursionProof {
        proof: crate::leaf::decode_proof(&crate::leaf::encode_proof(&rp.proof)).unwrap(),
        statement: other,
    };
    assert!(verify_wrap(rv.clone(), &wrong, &wrap).is_err());

    let l2 = build(SecurityLevel::Low, 3, random_circuit(3, 8, 9)).unwrap();
    let p2 = l2.prove(CTX).unwrap();
    let (root2, _) = crate::root::prove_root(&[(&l2, &p2)]).unwrap();
    let (rv2, rp2) = crate::root::verified_root(&[(&l2, &p2)], &root2).unwrap();
    assert_ne!(
        statement_digest(&rv, &rp.statement).unwrap(),
        statement_digest(&rv2, &rp2.statement).unwrap(),
        "same context, another circuit"
    );
    assert!(verify_wrap(rv2.clone(), &rp2, &wrap).is_err());
    // Proofs swapped, dropped or repeated fail where they are checked.
    let broken = |f: &dyn Fn(&mut Vec<Vec<u8>>)| {
        let mut proofs = wrap.proofs.clone();
        f(&mut proofs);
        crate::wrap::WrapProof { proofs }
    };
    for (what, w) in [
        ("swapped", broken(&|p| p.swap(1, 2))),
        ("top first", broken(&|p| p.rotate_right(1))),
        ("dropped", broken(&|p| drop(p.remove(1)))),
        ("repeated", broken(&|p| p[2] = p[1].clone())),
        ("extra", broken(&|p| p.push(p[0].clone()))),
    ] {
        assert!(verify_wrap(rv.clone(), &rp, &w).is_err(), "{what}");
    }
    // Another circuit's root wraps to another digest under the same top commitment.
    let top = verify_wrap(rv, &rp, &wrap).unwrap();
    let (_, top2) = crate::wrap::prove_wrap(rv2, &rp2).unwrap();
    assert_ne!(
        crate::wrap::snark_public_inputs(&top),
        crate::wrap::snark_public_inputs(&top2)
    );
    assert_eq!(
        crate::wrap::top_commitment(&top).unwrap(),
        crate::wrap::top_commitment(&top2).unwrap()
    );
}

/// Every tier and 1 to 4 leaves reach the fixed shape in both stages and one top commitment;
/// prints the chain's prove and verify times.
#[test]
#[ignore = "slow: 16 wraps"]
fn the_wrap_shape_matrix() {
    use crate::wrap::{prove_wrap, top_commitment, verify_wrap};
    use std::time::Instant;
    let mut seen = None;
    for level in [
        SecurityLevel::Low,
        SecurityLevel::Normal,
        SecurityLevel::High,
        SecurityLevel::Ultra,
    ] {
        let l = build(level, 3, gates()).unwrap();
        if level == SecurityLevel::Low {
            // Qubit counts and circuits.
            for q in [3usize, 5, 8] {
                let lq = build(level, q, random_circuit(q, 10, q as u64)).unwrap();
                let p = lq.prove(CTX).unwrap();
                let (root, _) = crate::root::prove_root(&[(&lq, &p)]).unwrap();
                let (rv, rp) = crate::root::verified_root(&[(&lq, &p)], &root).unwrap();
                let (_, top) = prove_wrap(rv, &rp).unwrap();
                let c = top_commitment(&top).unwrap();
                assert!(seen.get_or_insert(c.clone()) == &c, "n = {q}");
            }
        }
        for n in 1..=4u64 {
            let ps: Vec<LeafProof> = (0..n).map(|i| l.prove([i, 1, 2, 3]).unwrap()).collect();
            let leaves: Vec<_> = ps.iter().map(|p| (&l, p)).collect();
            let (root, _) = crate::root::prove_root(&leaves).unwrap();
            let (rv, rp) = crate::root::verified_root(&leaves, &root).unwrap();
            let t = Instant::now();
            let (wrap, top) = prove_wrap(rv.clone(), &rp).unwrap();
            let proved = t.elapsed();
            let t = Instant::now();
            verify_wrap(rv, &rp, &wrap).unwrap();
            let verified = t.elapsed();
            let c = top_commitment(&top).unwrap();
            assert!(seen.get_or_insert(c.clone()) == &c, "{level:?} leaves={n}");
            println!(
                "{level:?} leaves={n}: prove {proved:.1?} verify {verified:.1?} top {} B",
                wrap.proofs.last().unwrap().len(),
            );
        }
    }
}

/// Writes the SNARK fixtures wqc-snark-wrap tests against into `$WQC_SNARK_FIXTURES`: the
/// circuit, one task's witness and public inputs, and the Poseidon2 constants with vectors.
#[test]
#[ignore = "writes fixtures; run with WQC_SNARK_FIXTURES=<dir>"]
fn write_snark_fixtures() {
    use crate::snark::{poseidon2_constants, snark_inputs};
    use crate::wrap::snark_public_inputs;
    use p3_symmetric::Permutation;
    let dir = std::path::PathBuf::from(std::env::var("WQC_SNARK_FIXTURES").unwrap());
    let l = build(SecurityLevel::Low, 3, gates()).unwrap();
    let p = l.prove(CTX).unwrap();
    let (root, _) = crate::root::prove_root(&[(&l, &p)]).unwrap();
    let (rv, rp) = crate::root::verified_root(&[(&l, &p)], &root).unwrap();
    let (_, top) = crate::wrap::prove_wrap(rv, &rp).unwrap();
    let (c, w) = snark_inputs(&top).unwrap();
    let public = snark_public_inputs(&top);
    crate::snark::check(&c, &w, &public).unwrap();
    let tamper = snark_tamper_cases(&c, &w, &public);
    let write = |name: &str, v: &dyn erased::Json| {
        std::fs::write(dir.join(name), v.json()).unwrap();
    };
    write("circuit.json", &c);
    write("witness.json", &w);
    write("public.json", &public);
    write(
        "tamper.json",
        &serde_json::json!({ "prefix": TAMPER_PREFIX, "cases": tamper }),
    );
    let consts = poseidon2_constants();
    let perm = p3_recursion::builtin_config::fixed_goldilocks_poseidon2_8();
    let vectors: Vec<([u64; 8], [u64; 8])> = (0..8u64)
        .map(|k| {
            let s: [F; 8] =
                core::array::from_fn(|i| F::from_u64(k * 1_000_003 + i as u64 * 0xffff_ffff));
            let mut o = s;
            perm.permute_mut(&mut o);
            (
                s.map(|v| v.as_canonical_u64()),
                o.map(|v| v.as_canonical_u64()),
            )
        })
        .collect();
    write("poseidon2.json", &(consts, vectors));
}

/// Prefix of each operation kind and Poseidon2 stream that wqc-snark-wrap checks the tamper
/// cases on.
const TAMPER_PREFIX: usize = 260;

/// One change to a witness that [`crate::snark::check`] rejects, inside the first
/// [`TAMPER_PREFIX`] operations of each kind: wqc-snark-wrap checks its circuit rejects it too.
#[derive(serde::Serialize)]
struct TamperCase {
    name: &'static str,
    /// `[slot, coordinate, value]`
    slot: Option<[u64; 3]>,
    /// `[stream, row, element, value]`
    poseidon2_input: Option<[u64; 4]>,
    /// `[stream, row]`: flip the direction bit.
    poseidon2_bit: Option<[u64; 2]>,
    /// `[index, value]`
    public: Option<[u64; 2]>,
    /// What [`crate::snark::check`] reports.
    rust_error: String,
}

fn snark_tamper_cases(
    c: &crate::snark::SnarkCircuit,
    w: &crate::snark::SnarkWitness,
    public: &[u64],
) -> Vec<TamperCase> {
    let p = F::ORDER_U64;
    let bump = |v: u64| (v + 1) % p;
    let case = |name| TamperCase {
        name,
        slot: None,
        poseidon2_input: None,
        poseidon2_bit: None,
        public: None,
        rust_error: String::new(),
    };
    let mut cases = Vec::new();
    let mut slot = |name, s: u32, k: usize| {
        let mut t = case(name);
        t.slot = Some([s as u64, k as u64, bump(w.w[s as usize][k])]);
        cases.push(t);
    };
    slot("alu output", c.alu[100].out, 1);
    slot("recompose output", c.recompose[50].1, 0);
    slot("constant", c.consts[5].0, 0);
    let commitment_slot = c
        .publics
        .iter()
        .find(|(_, p)| *p == c.fixed[2].0)
        .unwrap()
        .0;
    slot("top commitment", commitment_slot, 0);
    let mut t = case("digest");
    t.public = Some([1, bump(public[1])]);
    cases.push(t);
    let rows = &c.poseidon2;
    let mut input = |name, s: usize, r: usize, e: usize, v: u64| {
        let mut t = case(name);
        t.poseidon2_input = Some([s as u64, r as u64, e as u64, v]);
        cases.push(t);
    };
    let chained = (100..TAMPER_PREFIX - 1)
        .find(|&r| !rows[0][r + 1].new_start && !rows[0][r + 1].merkle)
        .unwrap();
    input(
        "mmcs sponge chain",
        0,
        chained,
        7,
        w.poseidon2_inputs[0][chained][7] ^ 1,
    );
    let mmcs_start = (0..TAMPER_PREFIX)
        .find(|&r| rows[0][r].new_start && !rows[0][r].merkle && rows[0][r].inputs[2].is_some())
        .unwrap();
    input(
        "mmcs chain start capacity",
        0,
        mmcs_start,
        4,
        bump(w.poseidon2_inputs[0][mmcs_start][4]),
    );
    let cont = (50..TAMPER_PREFIX)
        .find(|&r| !rows[1][r].new_start)
        .unwrap();
    input(
        "challenger capacity chain",
        1,
        cont,
        5,
        bump(w.poseidon2_inputs[1][cont][5]),
    );
    input(
        "challenger chain start",
        1,
        0,
        4,
        bump(w.poseidon2_inputs[1][0][4]),
    );
    let merkle = (0..TAMPER_PREFIX).find(|&r| rows[0][r].merkle).unwrap();
    let mut t = case("merkle bit");
    t.poseidon2_bit = Some([0, merkle as u64]);
    cases.push(t);

    for t in &mut cases {
        let mut tw = w.clone();
        let mut tp = public.to_vec();
        if let Some([s, k, v]) = t.slot {
            tw.w[s as usize][k as usize] = v;
        }
        if let Some([s, r, e, v]) = t.poseidon2_input {
            tw.poseidon2_inputs[s as usize][r as usize][e as usize] = v;
        }
        if let Some([s, r]) = t.poseidon2_bit {
            let b = &mut tw.poseidon2_bits[s as usize][r as usize];
            *b = !*b;
        }
        if let Some([i, v]) = t.public {
            tp[i as usize] = v;
        }
        let err = crate::snark::check(c, &tw, &tp).expect_err(t.name);
        t.rust_error = err.to_string();
    }
    cases
}

#[cfg(test)]
mod erased {
    pub trait Json {
        fn json(&self) -> Vec<u8>;
    }
    impl<T: serde::Serialize> Json for T {
        fn json(&self) -> Vec<u8> {
            serde_json::to_vec(self).unwrap()
        }
    }
}

/// A circuit with no rounding step goes to one basis state times a unit phase, the same one
/// `execute` reaches; a circuit that rounds has none.
#[test]
fn monomial_state_matches_execution() {
    use crate::leaf::monomial_state;
    use crate::wire::parse_circuit;
    let cases = [
        // X on qubit 1: |010⟩.
        r#"[{"type":"X","params":1}]"#,
        // Z after X: −|001⟩.
        r#"[{"type":"X","params":0},{"type":"Z","params":0}]"#,
        // S after X: i|001⟩, then CNOT 0→2 and CZ 0,2: −i|101⟩.
        r#"[{"type":"X","params":0},{"type":"S","params":0},{"type":"CNOT","params":[0,2]},
            {"type":"CZ","params":[0,2]}]"#,
        // Y, CCNOT and RZ(π), with terminal MEASUREs.
        r#"[{"type":"Y","params":0},{"type":"X","params":1},{"type":"CCNOT","params":[0,1,2]},
            {"type":"RZ","params":[2,3.141592653589793]},
            {"type":"MEASURE","params":{"qubit":2,"cbit":0}}]"#,
        // H twice fuses to the identity.
        r#"[{"type":"H","params":0},{"type":"H","params":0},{"type":"X","params":2}]"#,
    ];
    for json in cases {
        let gates = parse_circuit(json).unwrap().gates;
        let (k, phase) = monomial_state(3, &gates).unwrap().expect(json);
        let state = execute(3, &gates).1;
        for (i, &amp) in state.iter().enumerate() {
            let want = if i == k {
                crate::exec::rot((S, 0), phase)
            } else {
                (0, 0)
            };
            assert_eq!(amp, want, "{json}: amplitude {i}");
        }
    }
    let rounds = parse_circuit(r#"[{"type":"H","params":0}]"#).unwrap().gates;
    assert_eq!(monomial_state(3, &rounds).unwrap(), None);
    assert!(
        monomial_state(MAX_QUBITS + 1, &[]).is_err(),
        "over MAX_QUBITS"
    );
}

/// The start of a segment, computed without keeping the head's rows, is the state the head's
/// gate rows end in, bit for bit: each earlier segment fused on its own and executed from the
/// previous one's end.
#[test]
fn segment_start_matches_the_executed_head() {
    use crate::leaf::segment_start;
    for n in 1..=5 {
        for seed in 0..6 {
            let all = random_circuit(n, 40, 100 * n as u64 + seed);
            let segs: Vec<Vec<Gate>> = all.chunks(7).map(<[Gate]>::to_vec).collect();
            let mut state = execute(n, &[]).1;
            for k in 0..=segs.len() {
                assert_eq!(
                    segment_start(n, &segs[..k]).unwrap(),
                    state,
                    "n = {n}, seed {seed}, segment {k}"
                );
                if let Some(seg) = segs.get(k) {
                    state = execute_from(n, seg, Some(&state)).1;
                }
            }
        }
    }
}

/// A segment leaf proves its segment from the state the earlier segments reach: the chain of
/// two segments gives `execute_from` over each in turn, a proof made from another initial
/// state fails the honest verifier, and the leaf from `|0…0⟩` is unchanged by segments.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn segment_leaf_proves_from_its_start() {
    use crate::leaf::{build_segment_verifier, segment_start};
    let n = 4;
    let all = random_circuit(n, 24, 11);
    let (first, second) = all.split_at(12);
    let (first, second) = (first.to_vec(), second.to_vec());

    // The second segment starts where the first, fused on its own, ends.
    let start = segment_start(n, std::slice::from_ref(&first)).unwrap();
    assert_eq!(start, execute(n, &first).1);
    assert_eq!(
        segment_start(n, &[]).unwrap(),
        execute(n, &[]).1,
        "no earlier segment: |0…0⟩"
    );
    let fin = execute_from(n, &second, Some(&start)).1;

    let seg = build_with_tamper(
        FRI,
        n,
        second.clone(),
        None,
        Some(start.clone()),
        Tamper::None,
    )
    .unwrap();
    let p = seg.prove(CTX).unwrap();
    let expected = statement(CTX, terminal_digest(&fin)).unwrap();
    assert_eq!(p.statement, expected);
    seg.verify(&p.proof, &expected).unwrap();

    // A verifier built the low-memory way from the same start accepts it.
    let v = build_segment_verifier(
        SecurityLevel::Low,
        n,
        second.clone(),
        Some(start.clone()),
        None,
    );
    assert!(v.is_ok());

    // A prover that starts from another state proves another relation: its proof fails the
    // honest verifier, against its own claim or the honest digest.
    let zero = segment_start(n, &[]).unwrap();
    let liar = build_with_tamper(
        FRI,
        n,
        second.clone(),
        None,
        Some(zero.clone()),
        Tamper::None,
    )
    .unwrap();
    let bad = liar.prove(CTX).unwrap();
    assert!(seg.verify(&bad.proof, &bad.statement).is_err());
    assert!(seg.verify(&bad.proof, &expected).is_err());

    // From |0…0⟩, a segment leaf reaches the plain leaf's digest; the two are separate
    // relations (different boundary tables), and each verifies only its own proof.
    let plain = build_with(FRI, n, second.clone()).unwrap();
    let from_zero =
        build_with_tamper(FRI, n, second.clone(), None, Some(zero), Tamper::None).unwrap();
    let (pp, pz) = (plain.prove(CTX).unwrap(), from_zero.prove(CTX).unwrap());
    assert_eq!(pp.statement, pz.statement);
    plain.verify(&pp.proof, &pp.statement).unwrap();
    assert!(plain.verify(&pz.proof, &pz.statement).is_err());
    assert!(from_zero.verify(&pp.proof, &pp.statement).is_err());
}

/// The last segment of a sampling task samples from the state the segments reach.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn segment_leaf_samples_its_final_state() {
    use crate::born::sample;
    use crate::leaf::segment_start;
    let first = vec![Gate::h(0), Gate::cnot(0, 1)];
    let last = vec![Gate::ry(1, 0.7), Gate::t(0)];
    let start = segment_start(2, std::slice::from_ref(&first)).unwrap();
    let l = build_with_tamper(
        FRI,
        2,
        last.clone(),
        Some(bell_sampling(64)),
        Some(start.clone()),
        Tamper::None,
    )
    .unwrap();
    let d = Dispatch {
        circuit_id: "c",
        sub_task_id: "s",
        node_id: "n",
        slice_id: "1",
    };
    let seed = 0x0123_4567_89AB_CDEF;
    let (p, counts) = l.prove_sampling(d.context(), seed).unwrap();
    let fin = execute_from(2, &last, Some(&start)).1;
    assert_eq!(
        counts,
        sample(&fin, &bell_sampling(64), seed).unwrap().counts
    );
    l.verify_sampling(&p.proof, &d, terminal_digest(&fin), seed, &counts)
        .unwrap();
}

/// A segment leaf's initial state has `2^n` amplitudes in a gate output's range.
#[test]
fn segment_initial_state_is_checked() {
    let zero = crate::leaf::segment_start(2, &[]).unwrap();
    let build =
        |init: Vec<C>| build_with_tamper(FRI, 2, vec![Gate::h(0)], None, Some(init), Tamper::None);
    assert!(build(zero[..2].to_vec()).is_err(), "too few amplitudes");
    let mut big = zero.clone();
    big[1] = (2 * S, 0);
    assert!(build(big).is_err(), "out of range");
    let mut low = zero;
    low[3] = (0, -2 * S);
    assert!(build(low).is_ok(), "−2S is in range");
}

/// 64 leaves at every tier wrap to the top commitment of one leaf, which bounds
/// [`crate::wrap::MAX_LEAVES`]; prints the root's and the wrap's prove times.
#[test]
#[ignore = "slow: a 64-leaf root per tier, about 35 minutes"]
fn the_wrap_takes_64_leaves() {
    use crate::wrap::{prove_wrap, top_commitment, verify_wrap, MAX_LEAVES};
    use std::time::Instant;
    let mut seen = None;
    for level in [
        SecurityLevel::Low,
        SecurityLevel::Normal,
        SecurityLevel::High,
        SecurityLevel::Ultra,
    ] {
        let l = build(level, 3, gates()).unwrap();
        for n in [1, MAX_LEAVES as u64] {
            let ps: Vec<LeafProof> = (0..n).map(|i| l.prove([i, 1, 2, 3]).unwrap()).collect();
            let leaves: Vec<_> = ps.iter().map(|p| (&l, p)).collect();
            let t = Instant::now();
            let (root, _) = crate::root::prove_root(&leaves).unwrap();
            let rooted = t.elapsed();
            let (rv, rp) = crate::root::verified_root(&leaves, &root).unwrap();
            let t = Instant::now();
            let (wrap, top) = prove_wrap(rv.clone(), &rp).unwrap();
            let proved = t.elapsed();
            verify_wrap(rv, &rp, &wrap).unwrap();
            let c = top_commitment(&top).unwrap();
            assert!(seen.get_or_insert(c.clone()) == &c, "{level:?} leaves={n}");
            println!("{level:?} leaves={n}: root {rooted:.1?}, wrap {proved:.1?}");
        }
    }
}

/// A root over segment leaves wraps to the same top commitment as a root over one plain leaf.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn segment_roots_wrap_to_the_same_top() {
    use crate::leaf::{build_segment, segment_start};
    use crate::wrap::{prove_wrap, top_commitment, verify_wrap};
    let n = 3;
    let (first, second) = (gates()[..4].to_vec(), gates()[4..].to_vec());
    let s0 = build_segment(
        SecurityLevel::Low,
        n,
        first.clone(),
        segment_start(n, &[]).unwrap(),
        None,
    )
    .unwrap();
    let s1 = build_segment(
        SecurityLevel::Low,
        n,
        second,
        segment_start(n, std::slice::from_ref(&first)).unwrap(),
        None,
    )
    .unwrap();
    let (p0, p1) = (
        s0.prove([0, 1, 2, 3]).unwrap(),
        s1.prove([1, 1, 2, 3]).unwrap(),
    );
    let leaves = [(&s0, &p0), (&s1, &p1)];
    let (root, _) = crate::root::prove_root(&leaves).unwrap();
    let (rv, rp) = crate::root::verified_root(&leaves, &root).unwrap();
    let (wrap, top) = prove_wrap(rv.clone(), &rp).unwrap();
    verify_wrap(rv, &rp, &wrap).unwrap();

    let plain = build(SecurityLevel::Low, n, gates()).unwrap();
    let pp = plain.prove(CTX).unwrap();
    let one = [(&plain, &pp)];
    let (root1, _) = crate::root::prove_root(&one).unwrap();
    let (rv1, rp1) = crate::root::verified_root(&one, &root1).unwrap();
    let (_, top1) = prove_wrap(rv1, &rp1).unwrap();
    assert_eq!(
        top_commitment(&top).unwrap(),
        top_commitment(&top1).unwrap()
    );
}

/// A leaf proof from before segment leaves (wqc-stark-engine 9d8d3a6, `FriParams::TESTING`,
/// `gates()` on 3 qubits, context `CTX`) still verifies: adding a table must leave a leaf from
/// `|0…0⟩` unchanged, since nodes and the orchestrator upgrade separately. The fixture is for
/// `gates()` as it is: changing that circuit means proving the fixture again (at a commit
/// before the change being guarded against).
#[test]
fn an_older_leaf_proof_still_verifies() {
    let proof = include_bytes!("../testdata/leaf_v2_testing_n3.proof");
    let words: Vec<u64> = serde_json::from_str(include_str!(
        "../testdata/leaf_v2_testing_n3.statement.json"
    ))
    .unwrap();
    let expected = honest_statement();
    assert_eq!(
        words,
        expected
            .iter()
            .map(|x| x.as_canonical_u64())
            .collect::<Vec<_>>()
    );
    build_with(FRI, 3, gates())
        .unwrap()
        .verify(&proof[..], &expected)
        .unwrap();
}

/// A sampling leaf proof from before segment leaves (9d8d3a6, `sampling_leaf`, seed 7, context
/// `CTX`) still verifies, statement and counts included. As for the unitary fixture, changing
/// `sampling_leaf`'s circuit means proving it again.
#[test]
fn an_older_sampling_leaf_proof_still_verifies() {
    use crate::born::counts_digest;
    use crate::leaf::sampling_statement;
    let proof = include_bytes!("../testdata/sampling_v2_testing_n2.proof");
    let fixture: serde_json::Value =
        serde_json::from_str(include_str!("../testdata/sampling_v2_testing_n2.json")).unwrap();
    let counts: Vec<u64> = serde_json::from_value(fixture["counts"].clone()).unwrap();
    let words: Vec<u64> = serde_json::from_value(fixture["statement"].clone()).unwrap();
    let gates = vec![Gate::h(0), Gate::cnot(0, 1), Gate::ry(1, 0.7)];
    let fin = execute(2, &gates).1;
    let expected =
        sampling_statement(CTX, terminal_digest(&fin), 7, 64, counts_digest(&counts)).unwrap();
    assert_eq!(
        words,
        expected
            .iter()
            .map(|x| x.as_canonical_u64())
            .collect::<Vec<_>>()
    );
    sampling_leaf(Tamper::None)
        .verify(&proof[..], &expected)
        .unwrap();
}

/// `execute_from` refuses an initial state of the wrong length instead of reading past it.
#[test]
#[should_panic(expected = "amplitudes")]
fn execute_from_panics_on_a_short_initial_state() {
    execute_from(2, &[Gate::h(0)], Some(&[(S, 0); 3]));
}

/// Above n = 16 a node budgets 3 gate rows per extra basis state; at or below it, the rows.
#[test]
fn effective_rows_count_states_above_sixteen_qubits() {
    use crate::leaf::effective_rows;
    assert_eq!(effective_rows(8, 1024), 1024);
    assert_eq!(effective_rows(16, 1 << 22), 1 << 22);
    assert_eq!(effective_rows(17, 1 << 16), (1 << 16) + 3 * (1 << 16));
    assert_eq!(
        effective_rows(20, 1 << 19),
        (1 << 19) + 3 * ((1 << 20) - (1 << 16))
    );
    assert_eq!(effective_rows(64, 0), u64::MAX);
}

/// A sampling leaf also budgets its Born tables: 1.5 gate rows per basis state, and 1.5 per
/// row of the draw table (`born::draw_rows`, padded to a power of two).
#[test]
fn sampling_effective_rows_count_the_born_tables() {
    use crate::born::draw_rows;
    use crate::leaf::sampling_effective_rows;
    assert_eq!(draw_rows(64), 424);
    assert_eq!(draw_rows(1 << 16), 136_284);
    assert_eq!(draw_rows(u32::MAX), 8_591_232_268);
    // A unitary leaf (0 shots) is effective_rows.
    assert_eq!(sampling_effective_rows(16, 1 << 17, 0), 1 << 17);
    assert_eq!(
        sampling_effective_rows(17, 1 << 16, 0),
        crate::leaf::effective_rows(17, 1 << 16)
    );
    // n = 16, 2^17 rows, 2^16 shots: states 2^16 · 3/2, draw table 2^18 · 3/2.
    assert_eq!(
        sampling_effective_rows(16, 1 << 17, 1 << 16),
        (1 << 17) + 98_304 + 393_216
    );
    assert_eq!(sampling_effective_rows(64, 0, 1), u64::MAX);
}

/// Peak RSS of sampling leaves measured on Linux (4 cores, every security level within 1%),
/// against a node's budget for them: 300 MB plus 4.6 KB per effective row, as wqc-core's
/// `SV_BASE_BYTES` and `SV_BYTES_PER_ROW`. The budget stays above each peak in the loop. It
/// falls short at 2^17 rows on 16 qubits with 64 shots (1.27 GiB against 1.31) because the
/// per-row budget already does at those rows for a unitary leaf (0.84 GiB against 0.97, 0.13
/// short); the Born tables add no shortfall of their own, so that point is held to the
/// unitary leaf's 0.13. The 20% a node keeps back covers both. A leaf of 2^17 rows and 2^16
/// shots took 2.64 GiB, past the 2.25 GiB of a testnet miner, whose 354,942 rows it now
/// exceeds. The tables of counts (2^cbits entries, at most 2^16) are left out: tens of MB at
/// most, within the 300 MB base.
#[test]
fn sampling_effective_rows_cover_measured_peaks() {
    use crate::leaf::sampling_effective_rows;
    const GIB: f64 = (1u64 << 30) as f64;
    let budget =
        |n, rows, shots| (300e6 + 4600.0 * sampling_effective_rows(n, rows, shots) as f64) / GIB;
    // (n, gate rows, shots, peak GiB)
    for (n, rows, shots, peak) in [
        (16, 1 << 17, 16_384, 1.474),
        (16, 1 << 17, 65_536, 2.644),
        (16, 327_680, 64, 2.075),
        (18, 1 << 18, 64, 3.822),
        (18, 1 << 18, 65_536, 4.482),
        (12, 1 << 13, 64, 0.186),
    ] {
        assert!(
            budget(n, rows, shots) > peak,
            "n = {n}, {rows} rows, {shots} shots"
        );
    }
    assert!(budget(16, 1 << 17, 64) > 1.313 - 0.13);
    assert!(sampling_effective_rows(16, 1 << 17, 1 << 16) > 354_942);
}

/// A leaf over 16 qubits proves and verifies like any other: one rounding step on 17 qubits.
#[test]
fn a_leaf_on_seventeen_qubits() {
    use crate::leaf::{gate_rows, Dispatch};
    let n = 17;
    let gates = vec![Gate::h(16), Gate::cnot(16, 0)];
    assert_eq!(gate_rows(n, &gates).unwrap(), 1 << 16);
    let leaf = build(SecurityLevel::Low, n, gates).unwrap();
    let d = Dispatch {
        circuit_id: "c",
        sub_task_id: "s",
        node_id: "n",
        slice_id: "0",
    };
    let proof = leaf.prove(d.context()).unwrap();
    let digest: [u64; 4] = std::array::from_fn(|i| proof.statement[4 + i].as_canonical_u64());
    leaf.verify_dispatch(&proof.proof, &d, digest).unwrap();
}
