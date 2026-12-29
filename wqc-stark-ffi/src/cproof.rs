//! The contraction proof (zk-STARK.md §6.8) for the orchestrator: a proof tree's shape,
//! a job's verification, and the recovery of `X` from every prime's residues.
//!
//! Each function but [`wqc_cproof_prove_job`] writes JSON into `out_buf` and returns its
//! length; the JSON carries `"error"` when the inputs are refused. `0` is a null required pointer, `-2` a buffer too
//! small for the answer, and `-99` a panic.

use std::ffi::c_char;
use std::panic::catch_unwind;
use std::slice;

use serde_json::{json, Value};
use wqc_cproof::{recover, Error, JobId, Setup};

use crate::{cstr_or_empty, unwind_to_ffi_code};

unsafe fn write_out(v: Value, out_buf: *mut u8, out_cap: u32) -> i32 {
    let bytes = v.to_string().into_bytes();
    if bytes.len() > out_cap as usize || bytes.len() > i32::MAX as usize {
        return -2;
    }
    slice::from_raw_parts_mut(out_buf, bytes.len()).copy_from_slice(&bytes);
    bytes.len() as i32
}

fn error(e: Error) -> Value {
    json!({ "error": e.to_string() })
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn shape_json(qubits: usize, circuit: &str, tree: &str) -> Result<Value, Error> {
    let setup = Setup::new(qubits, circuit, tree)?;
    let s = setup.shape();
    let (quorum_t, quorum_f) = wqc_cproof::tree_pass_cost(qubits, circuit, tree)?;
    Ok(json!({
        "tree_hash": hex(&setup.tree_hash),
        "leaves": s.leaves,
        "rounded": s.rounded,
        "leaf_legs": s.leaf_legs,
        "max_leaf_legs": s.max_leaf_legs,
        "shape_bits": s.shape_bits,
        "m": s.m,
        "rounds": s.rounds,
        "eps_log2": s.eps_log2,
        "above_t": s.above_t,
        "above_f": s.above_f,
        "leaf_flops": s.leaf_flops,
        "stored_bytes": s.stored_bytes,
        "peak_bytes": s.peak_bytes,
        "prime_bytes": s.prime_bytes,
        "quorum_t": quorum_t,
        "quorum_f": quorum_f,
    }))
}

/// The shape of a proof tree: what the orchestrator draws the line and splits the jobs by.
/// `m` and `eps_log2` are null when the prime pool cannot cover the shape bound.
///
/// # Safety
///
/// String pointers must be null-terminated UTF-8; `out_buf` must be writable for
/// `out_cap` bytes.
#[no_mangle]
pub unsafe extern "C" fn wqc_cproof_shape(
    qubits: u32,
    circuit_json: *const c_char,
    tree_json: *const c_char,
    out_buf: *mut u8,
    out_cap: u32,
) -> i32 {
    let result = catch_unwind(|| {
        if circuit_json.is_null() || tree_json.is_null() || out_buf.is_null() {
            return 0;
        }
        let v = shape_json(
            qubits as usize,
            cstr_or_empty(circuit_json),
            cstr_or_empty(tree_json),
        )
        .unwrap_or_else(error);
        write_out(v, out_buf, out_cap)
    });
    unwind_to_ffi_code(result)
}

/// Verifies one proof job (B.8 bytes) for the slice whose sliced edges take `values`
/// (`values[i]` on edge `sliced[i]`). Answers each prime's residues of `X` under `+ι` and
/// `−ι`, in prime order from `j_first`, and the slice's exponent `e`.
///
/// # Safety
///
/// String pointers must be null-terminated UTF-8; `values` and `proof` must reference
/// `values_len` and `proof_len` bytes; `out_buf` must be writable for `out_cap` bytes.
#[no_mangle]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn wqc_cproof_verify_job(
    qubits: u32,
    circuit_json: *const c_char,
    tree_json: *const c_char,
    values: *const u8,
    values_len: u32,
    sub_task_id: *const c_char,
    task_id: *const c_char,
    slice_id: *const c_char,
    m: u16,
    j_first: u16,
    j_count: u16,
    proof: *const u8,
    proof_len: u32,
    out_buf: *mut u8,
    out_cap: u32,
) -> i32 {
    let result = catch_unwind(|| {
        if circuit_json.is_null()
            || tree_json.is_null()
            || sub_task_id.is_null()
            || task_id.is_null()
            || slice_id.is_null()
            || proof.is_null()
            || out_buf.is_null()
            || (values.is_null() && values_len > 0)
        {
            return 0;
        }
        let values: &[u8] = if values_len == 0 {
            &[]
        } else {
            slice::from_raw_parts(values, values_len as usize)
        };
        let proof = slice::from_raw_parts(proof, proof_len as usize);
        let id = JobId {
            sub_task_id: cstr_or_empty(sub_task_id).as_bytes(),
            task_id: cstr_or_empty(task_id).as_bytes(),
            slice_id: cstr_or_empty(slice_id).as_bytes(),
            m,
            j_first,
            j_count,
        };
        let v = Setup::new(
            qubits as usize,
            cstr_or_empty(circuit_json),
            cstr_or_empty(tree_json),
        )
        .and_then(|s| s.verify_job(values, &id, proof))
        .map(|v| json!({ "residues": v.residues, "exponent": v.exponent }))
        .unwrap_or_else(error);
        write_out(v, out_buf, out_cap)
    });
    unwind_to_ffi_code(result)
}

/// Proves one job, as wqc-core does, and writes its B.8 bytes into `out_buf`: for tests
/// and tools that need a job the orchestrator would accept. Returns the length, `-1` when
/// the inputs are refused, `-2` when `out_cap` is too small, `0` on a null pointer, `-99` on
/// a panic.
///
/// # Safety
///
/// As [`wqc_cproof_verify_job`].
#[no_mangle]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn wqc_cproof_prove_job(
    qubits: u32,
    circuit_json: *const c_char,
    tree_json: *const c_char,
    values: *const u8,
    values_len: u32,
    sub_task_id: *const c_char,
    task_id: *const c_char,
    slice_id: *const c_char,
    m: u16,
    j_first: u16,
    j_count: u16,
    out_buf: *mut u8,
    out_cap: u32,
) -> i32 {
    let result = catch_unwind(|| {
        if circuit_json.is_null()
            || tree_json.is_null()
            || sub_task_id.is_null()
            || task_id.is_null()
            || slice_id.is_null()
            || out_buf.is_null()
            || (values.is_null() && values_len > 0)
        {
            return 0;
        }
        let values: &[u8] = if values_len == 0 {
            &[]
        } else {
            slice::from_raw_parts(values, values_len as usize)
        };
        let id = JobId {
            sub_task_id: cstr_or_empty(sub_task_id).as_bytes(),
            task_id: cstr_or_empty(task_id).as_bytes(),
            slice_id: cstr_or_empty(slice_id).as_bytes(),
            m,
            j_first,
            j_count,
        };
        let Ok(bytes) = Setup::new(
            qubits as usize,
            cstr_or_empty(circuit_json),
            cstr_or_empty(tree_json),
        )
        .and_then(|s| s.prove_job(values, &id)) else {
            return -1;
        };
        if bytes.len() > out_cap as usize || bytes.len() > i32::MAX as usize {
            return -2;
        }
        slice::from_raw_parts_mut(out_buf, bytes.len()).copy_from_slice(&bytes);
        bytes.len() as i32
    });
    unwind_to_ffi_code(result)
}

/// `X` from every prime's residues, `{"residues": [[r_plus, r_minus], …]}` for primes
/// `0..m` in order: `{"re": "<decimal>", "im": "<decimal>"}`. The amplitude is
/// `(re + i·im) / 2^e`.
///
/// # Safety
///
/// `residues_json` must be null-terminated UTF-8; `out_buf` must be writable for
/// `out_cap` bytes.
#[no_mangle]
pub unsafe extern "C" fn wqc_cproof_recover(
    residues_json: *const c_char,
    out_buf: *mut u8,
    out_cap: u32,
) -> i32 {
    let result = catch_unwind(|| {
        if residues_json.is_null() || out_buf.is_null() {
            return 0;
        }
        #[derive(serde::Deserialize)]
        struct In {
            residues: Vec<(u64, u64)>,
        }
        let v = serde_json::from_str::<In>(cstr_or_empty(residues_json))
            .map_err(|e| Error::Invalid(format!("residues JSON: {e}")))
            .and_then(|i| recover(&i.residues))
            .map(|(re, im)| json!({ "re": re.to_string(), "im": im.to_string() }))
            .unwrap_or_else(error);
        write_out(v, out_buf, out_cap)
    });
    unwind_to_ffi_code(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::ffi::CString;

    const Q: usize = 17;

    fn circuit() -> String {
        let mut g: Vec<String> = (0..Q)
            .map(|w| format!(r#"{{"type":"H","params":{w}}}"#))
            .collect();
        g.push(r#"{"type":"CNOT","params":[0,16]}"#.into());
        g.push(r#"{"type":"RZ","params":[16,0.4]}"#.into());
        g.push(r#"{"type":"CNOT","params":[3,9]}"#.into());
        g.push(r#"{"type":"T","params":5}"#.into());
        format!("[{}]", g.join(","))
    }

    fn tree() -> String {
        let mut ops: Vec<String> = (0..Q).map(|w| format!(r#"{{"ket0":{w}}}"#)).collect();
        ops.extend((0..Q + 4).map(|g| format!(r#"{{"gate":{g}}}"#)));
        ops.extend((0..Q).map(|w| format!(r#"{{"bra0":{w}}}"#)));
        let mut nodes = vec![format!(
            r#"{{"op":"contract","left":{},"right":{}}}"#,
            ops[0], ops[1]
        )];
        for (i, op) in ops[2..].iter().enumerate() {
            nodes.push(format!(
                r#"{{"op":"contract","left":{{"node":{i}}},"right":{op}}}"#
            ));
        }
        format!(r#"{{"kind":"network","nodes":[{}]}}"#, nodes.join(","))
    }

    fn call(f: impl FnOnce(*mut u8, u32) -> i32) -> Value {
        let mut buf = vec![0u8; 1 << 16];
        let n = f(buf.as_mut_ptr(), buf.len() as u32);
        assert!(n > 0, "ffi returned {n}");
        serde_json::from_slice(&buf[..n as usize]).unwrap()
    }

    #[test]
    fn shape_verify_and_recover() {
        let (c, t) = (
            CString::new(circuit()).unwrap(),
            CString::new(tree()).unwrap(),
        );
        let shape =
            call(|o, n| unsafe { wqc_cproof_shape(Q as u32, c.as_ptr(), t.as_ptr(), o, n) });
        assert!(shape.get("error").is_none(), "{shape}");
        let m = shape["m"].as_u64().unwrap() as u16;
        assert!(shape["eps_log2"].as_f64().unwrap() < -64.0);
        assert!(shape["quorum_t"].as_f64().unwrap() > shape["above_t"].as_f64().unwrap());

        let setup = Setup::new(Q, &circuit(), &tree()).unwrap();
        let id = JobId {
            sub_task_id: b"st",
            task_id: b"tk",
            slice_id: b"s0",
            m,
            j_first: 1,
            j_count: 1,
        };
        let proof = setup.prove_job(&[], &id).unwrap();
        let mut made = vec![0u8; proof.len()];
        let (st0, tk0, sl0) = (
            CString::new("st").unwrap(),
            CString::new("tk").unwrap(),
            CString::new("s0").unwrap(),
        );
        let n = unsafe {
            wqc_cproof_prove_job(
                Q as u32,
                c.as_ptr(),
                t.as_ptr(),
                std::ptr::null(),
                0,
                st0.as_ptr(),
                tk0.as_ptr(),
                sl0.as_ptr(),
                m,
                1,
                1,
                made.as_mut_ptr(),
                made.len() as u32,
            )
        };
        assert_eq!(n as usize, proof.len());
        assert_eq!(made, proof);
        let (st, tk, sl) = (
            CString::new("st").unwrap(),
            CString::new("tk").unwrap(),
            CString::new("s0").unwrap(),
        );
        let verify = |proof: &[u8]| {
            call(|o, n| unsafe {
                wqc_cproof_verify_job(
                    Q as u32,
                    c.as_ptr(),
                    t.as_ptr(),
                    std::ptr::null(),
                    0,
                    st.as_ptr(),
                    tk.as_ptr(),
                    sl.as_ptr(),
                    m,
                    1,
                    1,
                    proof.as_ptr(),
                    proof.len() as u32,
                    o,
                    n,
                )
            })
        };
        let ok = verify(&proof);
        assert_eq!(ok["residues"].as_array().unwrap().len(), 1, "{ok}");
        assert!(ok["exponent"].as_i64().is_some());
        let mut bad = proof.clone();
        *bad.last_mut().unwrap() ^= 1;
        assert!(verify(&bad)["error"]
            .as_str()
            .unwrap()
            .starts_with("refused"));

        // X = 5 − 3i from its residues under ±ι.
        let rs: Vec<(u64, u64)> = wqc_cproof::field::primes()[..3]
            .iter()
            .map(|&p| {
                let f = wqc_cproof::field::Field::new(p);
                let at = |s: u64| (5 + p - 3 * s % p) % p;
                (at(f.iota), at(p - f.iota))
            })
            .collect();
        let input = CString::new(json!({ "residues": rs }).to_string()).unwrap();
        let x = call(|o, n| unsafe { wqc_cproof_recover(input.as_ptr(), o, n) });
        assert_eq!(x, json!({"re": "5", "im": "-3"}));

        let small = unsafe { wqc_cproof_recover(input.as_ptr(), [0u8; 4].as_mut_ptr(), 4) };
        assert_eq!(small, -2);
    }
}
