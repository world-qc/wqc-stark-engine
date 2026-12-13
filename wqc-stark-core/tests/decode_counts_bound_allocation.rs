//! A count read from proof bytes must not size an allocation before the bytes
//! for it are there. An allocation the host refuses aborts the process (Rust
//! does not unwind on it), so the FFI's `catch_unwind` would not stop it: one
//! crafted proof would end the orchestrator. This binary's allocator refuses
//! any single allocation over `LIMIT`, as a host without the memory does, so a
//! decoder that trusts a count aborts the test.

use std::alloc::{GlobalAlloc, Layout, System};

const LIMIT: usize = 256 << 20;

struct Refusing;

unsafe impl GlobalAlloc for Refusing {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if layout.size() > LIMIT {
            return std::ptr::null_mut();
        }
        System.alloc(layout)
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        System.dealloc(ptr, layout)
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        if layout.size() > LIMIT {
            return std::ptr::null_mut();
        }
        System.alloc_zeroed(layout)
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        if new_size > LIMIT {
            return std::ptr::null_mut();
        }
        System.realloc(ptr, layout, new_size)
    }
}

#[global_allocator]
static ALLOC: Refusing = Refusing;

use wqc_stark_core::distribution::decode_distribution_segment_v1;
use wqc_stark_core::trajectory::decode_trajectory_segment;
use wqc_stark_core::{decode_distribution_segment, verify_stark_proof_core, StarkContext};

const MAX: [u8; 4] = u32::MAX.to_le_bytes();

fn cstr(out: &mut Vec<u8>, s: &str) {
    out.extend_from_slice(s.as_bytes());
    out.push(0);
}

/// Trajectory payload header: seed, shots, spec hash, digest, and for V2 the
/// qubit count and unitary link.
fn traj_header(v2: bool) -> Vec<u8> {
    let mut p = Vec::new();
    p.extend_from_slice(&7u64.to_le_bytes());
    p.extend_from_slice(&1u64.to_le_bytes());
    cstr(&mut p, "");
    cstr(&mut p, "d");
    if v2 {
        p.extend_from_slice(&2u32.to_le_bytes());
        cstr(&mut p, "");
    }
    p
}

/// One shot with no classical bits, ending just before its MEASURE count.
fn traj_shot_prefix(p: &mut Vec<u8>) {
    p.extend_from_slice(&1u32.to_le_bytes()); // shot count
    p.extend_from_slice(&0u64.to_le_bytes()); // shot index
    p.extend_from_slice(&7u64.to_le_bytes()); // shot seed
    cstr(p, "0");
    p.extend_from_slice(&0u32.to_le_bytes()); // classical bits
}

#[test]
fn trajectory_counts_past_their_bytes_are_refused() {
    for (marker, v2) in [
        (&b"_M31_TRAJ_V1_"[..], false),
        (&b"_M31_TRAJ_V2_"[..], true),
    ] {
        let mut shots = traj_header(v2);
        shots.extend_from_slice(&MAX);
        assert!(
            decode_trajectory_segment(&shots, marker).is_none(),
            "shots, v2={v2}"
        );

        let mut measures = traj_header(v2);
        traj_shot_prefix(&mut measures);
        measures.extend_from_slice(&MAX);
        assert!(
            decode_trajectory_segment(&measures, marker).is_none(),
            "MEASUREs, v2={v2}"
        );
    }

    let mut witnesses = traj_header(true);
    witnesses.extend_from_slice(&0u32.to_le_bytes()); // no shots
    witnesses.extend_from_slice(&MAX);
    assert!(
        decode_trajectory_segment(&witnesses, b"_M31_TRAJ_V2_").is_none(),
        "witnesses"
    );

    let mut state = traj_header(true);
    state.extend_from_slice(&0u32.to_le_bytes()); // no shots
    state.extend_from_slice(&1u32.to_le_bytes()); // one witness
    state.extend_from_slice(&0u32.to_le_bytes()); // qubit
    state.extend_from_slice(&0f64.to_le_bytes());
    state.extend_from_slice(&0f64.to_le_bytes());
    state.extend_from_slice(&MAX); // its state's length
    state.push(0); // its digest, empty: the witness is whole
    assert!(
        decode_trajectory_segment(&state, b"_M31_TRAJ_V2_").is_none(),
        "state"
    );
}

/// Distribution payload up to the probability count (V2 has the spec hash).
fn dist_header(v2: bool) -> Vec<u8> {
    let mut p = Vec::new();
    p.extend_from_slice(&7u64.to_le_bytes());
    p.extend_from_slice(&1u64.to_le_bytes());
    if v2 {
        cstr(&mut p, "");
    }
    cstr(&mut p, "d");
    p
}

#[test]
fn distribution_counts_past_their_bytes_are_refused() {
    let mut probs = dist_header(true);
    probs.extend_from_slice(&MAX);
    assert!(
        decode_distribution_segment(&probs, 0).is_none(),
        "probabilities"
    );

    let mut probs_v1 = dist_header(false);
    probs_v1.extend_from_slice(&MAX);
    assert!(
        decode_distribution_segment_v1(&probs_v1, 0).is_none(),
        "probabilities v1"
    );

    // A Born binding after no probabilities: qubits, classical bits, then counts.
    let binding = |cbits: u32, tail: &[u8]| {
        let mut p = dist_header(true);
        p.extend_from_slice(&0u32.to_le_bytes());
        p.extend_from_slice(&1u32.to_le_bytes());
        p.extend_from_slice(&cbits.to_le_bytes());
        p.extend_from_slice(tail);
        p
    };
    assert!(
        decode_distribution_segment(&binding(1, &MAX), 0).is_none(),
        "Born MEASUREs"
    );
    let mut no_measure_then_state = 0u32.to_le_bytes().to_vec();
    no_measure_then_state.extend_from_slice(&MAX);
    assert!(
        decode_distribution_segment(&binding(1, &no_measure_then_state), 0).is_none(),
        "Born state"
    );
}

#[test]
fn a_born_binding_names_no_more_classical_bits_than_submit_takes() {
    // One qubit, the |0> state, one MEASURE into cbit 0: honest at 16 bits,
    // refused past them (every basis state's key is built at this length).
    let segment = |cbits: u32| {
        let mut p = dist_header(true);
        p.extend_from_slice(&0u32.to_le_bytes()); // no probabilities
        p.extend_from_slice(&1u32.to_le_bytes()); // qubits
        p.extend_from_slice(&cbits.to_le_bytes());
        p.extend_from_slice(&1u32.to_le_bytes()); // one MEASURE
        p.extend_from_slice(&0u32.to_le_bytes());
        p.extend_from_slice(&0u32.to_le_bytes());
        p.extend_from_slice(&2u32.to_le_bytes()); // two amplitudes
        for v in [1.0f64, 0.0, 0.0, 0.0] {
            p.extend_from_slice(&v.to_le_bytes());
        }
        decode_distribution_segment(&p, 0)
    };
    assert!(
        segment(16).and_then(|(s, _)| s.born_binding).is_some(),
        "16 bits"
    );
    assert!(segment(17).is_none(), "17 bits");
    assert!(segment(u32::MAX).is_none(), "u32::MAX bits");
}

#[test]
fn a_born_binding_measures_only_its_qubits_into_its_bits() {
    // Two qubits, two classical bits; the verifier indexes the outcome's bits
    // and qubits by a MEASURE's, so one out of range must not pass.
    let segment = |qubit: u32, cbit: u32| {
        let mut p = dist_header(true);
        p.extend_from_slice(&0u32.to_le_bytes()); // no probabilities
        p.extend_from_slice(&2u32.to_le_bytes()); // qubits
        p.extend_from_slice(&2u32.to_le_bytes()); // classical bits
        p.extend_from_slice(&1u32.to_le_bytes()); // one MEASURE
        p.extend_from_slice(&qubit.to_le_bytes());
        p.extend_from_slice(&cbit.to_le_bytes());
        p.extend_from_slice(&4u32.to_le_bytes()); // four amplitudes
        for v in [1.0f64, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0] {
            p.extend_from_slice(&v.to_le_bytes());
        }
        decode_distribution_segment(&p, 0)
    };
    assert!(
        segment(1, 1).and_then(|(s, _)| s.born_binding).is_some(),
        "in range"
    );
    assert!(segment(2, 0).is_none(), "qubit out of range");
    assert!(segment(0, 2).is_none(), "cbit out of range");
}

/// The path the orchestrator takes: its FFI verifies a result's proof with
/// `verify_stark_proof_core`, which reads the trajectory tail of a v2 proof
/// before any STARK. 72 bytes, no proof in them.
#[test]
fn a_proof_whose_trajectory_claims_u32_max_shots_is_refused() {
    let sub = "sub-1";
    let mut payload = traj_header(true);
    payload.extend_from_slice(&MAX);
    let mut proof = sub.as_bytes().to_vec();
    proof.extend_from_slice(b"_M31_PLONKY3_STARK_V2_");
    proof.extend_from_slice(b"_M31_TRAJ_V2_");
    proof.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    proof.extend_from_slice(&payload);
    let ctx = StarkContext {
        circuit_id: "c",
        sub_task_id: sub,
        node_id: "n",
        slice_id: "0",
        output_hash: "h",
        terminal_statevector_digest: "",
        measurement_spec_hash: "",
        security_level: "low",
    };
    assert!(!verify_stark_proof_core(&ctx, &proof));
}
