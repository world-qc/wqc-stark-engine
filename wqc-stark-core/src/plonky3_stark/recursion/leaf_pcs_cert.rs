//! Leaf uni-STARK PCS opening certificates (R3-M3e / M4c / FriFold B5).
//!
//! Mirrors AggregationAir M3d flow on a leaf `Proof`: OOD, FriFold, and Val/Challenge
//! Mmcs. DeepRo is host-only (no steps): the FriFold bind rebuilds the DEEP quotient
//! for every quotient chunk. Certificates with DeepRo steps still verify. Skips natural-row LDE
//! rebuild (no prover_data); `merkle_fold` reuses query-0 ValMmcs trace path.
//!
//! **Production (E5b shrink):** Mmcs / FriFold / OOD / DeepRo ship **host-only** — nested Circle
//! STARKs are stripped/empty; bind verifies Merkle digests from retained siblings and
//! native fold/OOD algebra. Optional M4c group STARKs and FriFold group STARKs remain
//! on the verify path when present (benchmarks / legacy wires).

use p3_commit::Mmcs;
use p3_mersenne_31::Mersenne31;
use p3_uni_stark::Proof;
use sha3::{Digest, Sha3_256};

use crate::aggregation::{
    is_born_leaf_proof, is_trajectory_leaf_proof, is_unitary_born_leaf_compose,
    is_unitary_trajectory_leaf_compose, parse_leaf_binding, parsed_to_stark_context,
    split_unitary_aux_compose,
};
use crate::aggregation::{parse_born_leaf_prefix, parse_trajectory_leaf_prefix};
use crate::distribution::base_proof_without_distribution_tail;
use crate::plonky3_stark::config::{ValMmcs, WqcStarkConfig};
use crate::plonky3_stark::shot_sampling_stark::split_shot_sampling_from_bundle;
use crate::plonky3_stark::transcript_born::BORN_STARK_INNER_MARKER;
use crate::plonky3_stark::transcript_trajectory_stark::{
    TRAJ_MARG_STARK_INNER_MARKER, TRAJ_SHOT_STARK_INNER_MARKER,
};
use crate::plonky3_stark::transcript_v2::decode_proof_v2_plonky3_bytes;
use crate::plonky3_stark::{split_born_stark_tail, split_trajectory_stark_tail};
use crate::trajectory::base_proof_without_aux_tails;

use super::deep_ro_air::{verify_deep_ro_proof, DeepRoStepProof};
use super::deep_ro_bind::bind_deep_ro_leaf_bundle_to_proof;
use super::deep_ro_leaf_trace_air::{verify_deep_ro_leaf_trace_proof, DeepRoLeafTraceStepProof};
use super::fri_fold_air::FriFoldStepProof;
use super::fri_fold_bind::fri_fold_bundle_from_proof;
use super::fri_fold_m4c::{
    apply_leaf_fri_fold_m4c_folds_with_queries, bind_fri_fold_with_groups, LeafFriFoldGroups,
};
use super::fri_fs_replay::fri_queries_from_proof;
use super::fri_mmcs_bind::{
    fri_mmcs_bundle_from_proof_drop_nested, AggFriMmcsBundle, FriChalMmcsQueryProof,
    FriValMmcsQueryProof,
};
use super::fri_mmcs_group_m4b::nested_fri_queries;
use super::fri_mmcs_m4c::{
    apply_leaf_mmcs_m4c_folds, bind_leaf_mmcs_with_groups, LeafMmcsFoldGroups,
};
use super::fri_mmcs_path::FriMmcsPathProof;
use super::mmcs_group_fold::MmcsGroupFoldProof;
use super::ood_air::{verify_ood_proof, OodStepProof};
use super::ood_bind::verify_leaf_ood_step;
use super::ood_native::generate_leaf_ood_proof_with_queries;
use super::opening_cert::LEAF_PCS_MAX_SIBLINGS;
use super::pcs_geom::{
    validate_born_recursion_width, LeafKind, LEAF_DEEP_RO_MAX_WIDTH, UNITARY_TRACE_WIDTH,
};
use super::pcs_memory::{depth_hint_from_degree_bits, plan_pcs_memory};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeafPcsCertificate {
    pub kind: LeafKind,
    pub trace_width: u32,
    pub degree_bits: u32,
    /// SHA3-256 of (kind byte ‖ postcard of trace commitment roots).
    pub stmt_digest: [u8; 32],
    pub trace_commitment: [u8; 32],
    /// LDE statement open deferred for leaves (always 0 / empty).
    pub lde_index: u32,
    pub lde_row: Vec<Mersenne31>,
    pub siblings: Vec<[u8; 32]>,
    /// Query-0 ValMmcs trace path (may be STARK-stripped when `mmcs_groups.val_trace` is set).
    pub merkle_fold: FriMmcsPathProof,
    /// M4c group folds for eligible single-matrix Val/Chal paths (`LEAF_MMCS_FOLD_V`).
    pub mmcs_groups: LeafMmcsFoldGroups,
    /// B5 FriFold group folds (`LEAF_FRI_FOLD_V`); residual steps keep limbs only.
    pub fri_fold_groups: LeafFriFoldGroups,
    pub fri_fold_ys: Vec<FriFoldStepProof>,
    pub fri_folds: Vec<FriFoldStepProof>,
    pub deep_ros: Vec<DeepRoStepProof>,
    pub deep_ro_traces: Vec<DeepRoLeafTraceStepProof>,
    /// R3 OOD: in-circuit constraint fold + quotient check at ζ.
    pub ood: OodStepProof,
    pub fri_val_mmcs: Vec<FriValMmcsQueryProof>,
    pub fri_chal_mmcs: Vec<FriChalMmcsQueryProof>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeafPcsBundle {
    pub certs: Vec<LeafPcsCertificate>,
}

/// Approximate nested-STARK payload sizes inside a leaf PCS certificate (postcard blobs).
#[derive(Debug, Clone, Copy, Default)]
pub struct LeafPcsStarkSizes {
    pub mmcs_groups: usize,
    pub fri_fold: usize,
    pub deep_ro: usize,
    pub ood: usize,
    pub total: usize,
}

/// Sums `group_stark` / `fold_stark` / `deep_stark` / `ood_stark` lengths (excludes meta / digests).
pub fn leaf_pcs_stark_sizes(cert: &LeafPcsCertificate) -> LeafPcsStarkSizes {
    let group_bytes =
        |gs: &[MmcsGroupFoldProof]| -> usize { gs.iter().map(|g| g.group_stark_len()).sum() };
    let mmcs_groups = group_bytes(&cert.mmcs_groups.val_trace)
        + group_bytes(&cert.mmcs_groups.val_quot)
        + group_bytes(&cert.mmcs_groups.val_quot_batch)
        + group_bytes(&cert.mmcs_groups.chal_first_layer)
        + group_bytes(&cert.mmcs_groups.chal_commit);
    let fri_fold = cert
        .fri_fold_groups
        .fold_ys
        .as_ref()
        .map(|g| g.group_stark.len())
        .unwrap_or(0)
        + cert
            .fri_fold_groups
            .fold_xs_by_log_h
            .iter()
            .map(|g| g.group_stark.len())
            .sum::<usize>()
        + cert
            .fri_fold_ys
            .iter()
            .map(|f| f.fold_stark.len())
            .sum::<usize>()
        + cert
            .fri_folds
            .iter()
            .map(|f| f.fold_stark.len())
            .sum::<usize>();
    let deep_ro = cert
        .deep_ros
        .iter()
        .map(|d| d.deep_stark.len())
        .sum::<usize>()
        + cert
            .deep_ro_traces
            .iter()
            .map(|d| d.deep_stark.len())
            .sum::<usize>();
    let ood = cert.ood.ood_stark.len();
    LeafPcsStarkSizes {
        mmcs_groups,
        fri_fold,
        deep_ro,
        ood,
        total: mmcs_groups + fri_fold + deep_ro + ood,
    }
}

/// Sums nested-STARK sizes across every cert in a leaf PCS bundle.
pub fn leaf_bundle_stark_sizes(bundle: &LeafPcsBundle) -> LeafPcsStarkSizes {
    let mut out = LeafPcsStarkSizes::default();
    for cert in &bundle.certs {
        let s = leaf_pcs_stark_sizes(cert);
        out.mmcs_groups += s.mmcs_groups;
        out.fri_fold += s.fri_fold;
        out.deep_ro += s.deep_ro;
        out.ood += s.ood;
        out.total += s.total;
    }
    out
}

fn commitment_root(com: &<ValMmcs as Mmcs<Mersenne31>>::Commitment) -> Result<[u8; 32], String> {
    com.roots()
        .first()
        .copied()
        .ok_or_else(|| "empty MerkleCap commitment".into())
}

/// `sha3_256(kind ‖ postcard(trace commitment))`.
pub fn leaf_stmt_digest(kind: LeafKind, proof: &Proof<WqcStarkConfig>) -> Result<[u8; 32], String> {
    let mut h = Sha3_256::new();
    h.update([kind as u8]);
    let roots = postcard::to_allocvec(&proof.commitments.trace)
        .map_err(|e| format!("postcard encode trace commitment: {e}"))?;
    h.update(&roots);
    let dig = h.finalize();
    let mut out = [0u8; 32];
    out.copy_from_slice(&dig);
    Ok(out)
}

fn path_self_check_val(qp: &FriValMmcsQueryProof) -> bool {
    let trace_ok =
        qp.trace_path.depth as usize == qp.trace_siblings.len() && !qp.trace_siblings.is_empty();
    if !trace_ok {
        return false;
    }
    if qp.quot_batch.is_some() {
        !qp.quot_siblings.is_empty()
    } else {
        qp.quot_path.depth as usize == qp.quot_siblings.len() && !qp.quot_siblings.is_empty()
    }
}

fn path_self_check_chal(qp: &FriChalMmcsQueryProof) -> bool {
    !qp.first_layer.siblings.is_empty()
        && qp.commit_paths.len() == qp.commit_siblings.len()
        && qp.commit_paths.len() == qp.commit_indices.len()
        && qp
            .commit_paths
            .iter()
            .zip(qp.commit_siblings.iter())
            .all(|(p, s)| p.depth as usize == s.len() && !s.is_empty())
}

fn num_outcomes_from_width(width: usize) -> Result<usize, String> {
    validate_born_recursion_width(width)
}

fn validate_leaf_recursion_trace_width(kind: LeafKind, trace_width: usize) -> Result<(), String> {
    if trace_width == 0 || trace_width > LEAF_DEEP_RO_MAX_WIDTH {
        return Err(format!(
            "unsupported leaf trace width {trace_width} (max W={LEAF_DEEP_RO_MAX_WIDTH} for in-circuit Keccak)"
        ));
    }
    match kind {
        LeafKind::Unitary => {
            if trace_width != UNITARY_TRACE_WIDTH {
                return Err(format!(
                    "unitary width {trace_width} != {UNITARY_TRACE_WIDTH}"
                ));
            }
        }
        LeafKind::Born | LeafKind::TrajMarginal => {
            validate_born_recursion_width(trace_width)?;
        }
        LeafKind::ShotSampling => {}
    }
    Ok(())
}

enum LeafOodParams {
    Unitary,
    Distribution { num_outcomes: usize },
    Shot,
}

fn ood_params_for_kind(
    kind: LeafKind,
    proof: &Proof<WqcStarkConfig>,
) -> Result<LeafOodParams, String> {
    match kind {
        LeafKind::Unitary => Ok(LeafOodParams::Unitary),
        LeafKind::Born | LeafKind::TrajMarginal => {
            let width = proof.opened_values.trace_local.len();
            Ok(LeafOodParams::Distribution {
                num_outcomes: num_outcomes_from_width(width)?,
            })
        }
        LeafKind::ShotSampling => Ok(LeafOodParams::Shot),
    }
}

/// Builds a PCS certificate for a leaf uni-STARK proof (FRI-path focus).
pub fn build_leaf_pcs_certificate(
    proof: &Proof<WqcStarkConfig>,
    kind: LeafKind,
    stmt_digest: [u8; 32],
) -> Result<LeafPcsCertificate, String> {
    let expected = leaf_stmt_digest(kind, proof)?;
    if expected != stmt_digest {
        return Err("stmt_digest mismatch".into());
    }
    let trace_width = proof.opened_values.trace_local.len();
    validate_leaf_recursion_trace_width(kind, trace_width)?;

    // C13×C11: estimate peak; refuse or spill (lower Mmcs chunk) before heavy prove.
    let mem_plan = plan_pcs_memory(
        proof.degree_bits,
        Some(depth_hint_from_degree_bits(proof.degree_bits)),
        fri_queries_from_proof(proof)?,
    )?;
    if let Some(budget) = mem_plan.budget_bytes {
        println!(
            "[LeafPcs] memory plan: est={:.2} GiB budget={:.2} GiB chunk={}{}",
            mem_plan.estimate_bytes as f64 / (1024.0 * 1024.0 * 1024.0),
            budget as f64 / (1024.0 * 1024.0 * 1024.0),
            mem_plan.effective_chunk,
            if mem_plan.spilled {
                format!(" (spilled from {})", mem_plan.requested_chunk)
            } else {
                String::new()
            },
        );
    }
    let _chunk_guard = mem_plan.enter_chunk_override();

    let proven_queries = fri_queries_from_proof(proof)?;
    let nested_queries = nested_fri_queries(proven_queries);

    let ood_params = ood_params_for_kind(kind, proof)?;
    let num_outcomes = match ood_params {
        LeafOodParams::Distribution { num_outcomes } => num_outcomes,
        _ => 0,
    };
    let ood = generate_leaf_ood_proof_with_queries(proof, kind, num_outcomes, nested_queries)
        .map_err(|e| format!("R3-M3e leaf OOD prove failed: {e}"))?;
    if !verify_ood_proof(&ood) {
        return Err("R3-M3e leaf OOD self-check failed".into());
    }

    let mut fri_bundle = fri_fold_bundle_from_proof(proof, trace_width)
        .map_err(|e| format!("R3-M3e FRI fold witness collect failed: {e}"))?;
    // DeepRo binds against fold_y limbs before group-fold strips (limbs retained).

    // DeepRo steps are host-only: the FriFold bind rebuilds every query's DEEP quotient
    // (trace at ζ and ζ·g, each quotient chunk at ζ) and folds it to `final_poly`, which
    // is all a DeepRo step's AIR constrains.
    let deep_ros = Vec::new();
    let deep_ro_traces = Vec::new();

    let fri_fold_groups =
        apply_leaf_fri_fold_m4c_folds_with_queries(&mut fri_bundle, nested_queries)
            .map_err(|e| format!("R3-B5 FriFold group fold failed: {e}"))?;
    bind_fri_fold_with_groups(
        proof,
        &fri_bundle.fold_ys,
        &fri_bundle.fold_xs,
        &fri_fold_groups,
        trace_width,
    )
    .map_err(|e| format!("R3-B5 FriFold group bind failed: {e}"))?;

    // Query-streaming Mmcs: drop nested Keccak STARKs after each path self-check.
    let mut mmcs_bundle = fri_mmcs_bundle_from_proof_drop_nested(proof, trace_width)
        .map_err(|e| format!("R3-M3e FRI Mmcs prove failed: {e}"))?;
    if mmcs_bundle.val.len() != proven_queries || mmcs_bundle.chal.len() != proven_queries {
        return Err(format!(
            "unexpected FRI Mmcs counts: val={}, chal={}, want {proven_queries}",
            mmcs_bundle.val.len(),
            mmcs_bundle.chal.len()
        ));
    }
    for (i, qp) in mmcs_bundle.val.iter().enumerate() {
        if !path_self_check_val(qp) {
            return Err(format!("R3-M3e ValMmcs self-check failed at query {i}"));
        }
        if qp.trace_siblings.len() > LEAF_PCS_MAX_SIBLINGS
            || qp.quot_siblings.len() > LEAF_PCS_MAX_SIBLINGS
        {
            return Err(format!("R3-M3e ValMmcs siblings too deep at query {i}"));
        }
    }
    for (i, qp) in mmcs_bundle.chal.iter().enumerate() {
        if !path_self_check_chal(qp) {
            return Err(format!(
                "R3-M3e ChallengeMmcs self-check failed at query {i}"
            ));
        }
    }
    // Nested bind skipped: paths are already digest-verified during drop_nested prove.
    let mmcs_groups = apply_leaf_mmcs_m4c_folds(proof, trace_width, &mut mmcs_bundle)
        .map_err(|e| format!("R3-M4c Mmcs group fold failed: {e}"))?;
    bind_leaf_mmcs_with_groups(proof, &mmcs_bundle, &mmcs_groups, trace_width)
        .map_err(|e| format!("R3-M4c Mmcs group bind failed: {e}"))?;
    let _ =
        super::fri_mmcs_m4c::strip_val_mmcs_siblings_for_groups(&mut mmcs_bundle.val, &mmcs_groups);
    let _ = super::fri_mmcs_m4c::strip_chal_mmcs_siblings_for_groups(
        &mut mmcs_bundle.chal,
        &mmcs_groups,
    );

    let trace_commitment = commitment_root(&proof.commitments.trace)?;
    let merkle_fold = mmcs_bundle.val[0].trace_path.clone();

    Ok(LeafPcsCertificate {
        kind,
        trace_width: trace_width as u32,
        degree_bits: proof.degree_bits as u32,
        stmt_digest,
        trace_commitment,
        lde_index: 0,
        lde_row: Vec::new(),
        siblings: Vec::new(),
        merkle_fold,
        mmcs_groups,
        fri_fold_groups,
        fri_fold_ys: fri_bundle.fold_ys,
        fri_folds: fri_bundle.fold_xs,
        deep_ros,
        deep_ro_traces,
        ood,
        fri_val_mmcs: mmcs_bundle.val,
        fri_chal_mmcs: mmcs_bundle.chal,
    })
}

/// Host-verifies a leaf PCS certificate against the Plonky3 proof.
pub fn verify_leaf_pcs_certificate(
    proof: &Proof<WqcStarkConfig>,
    cert: &LeafPcsCertificate,
) -> bool {
    let expect_stmt = match leaf_stmt_digest(cert.kind, proof) {
        Ok(d) => d,
        Err(e) => {
            eprintln!("[LeafPcsCertificate] Failed: stmt: {e}");
            return false;
        }
    };
    if expect_stmt != cert.stmt_digest {
        eprintln!("[LeafPcsCertificate] Failed: stmt_digest mismatch");
        return false;
    }
    let trace_width = proof.opened_values.trace_local.len();
    if cert.trace_width as usize != trace_width || cert.degree_bits as usize != proof.degree_bits {
        eprintln!("[LeafPcsCertificate] Failed: geom mismatch");
        return false;
    }
    if validate_leaf_recursion_trace_width(cert.kind, trace_width).is_err() {
        eprintln!("[LeafPcsCertificate] Failed: trace width exceeds recursion Keccak cap");
        return false;
    }
    let root = match commitment_root(&proof.commitments.trace) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("[LeafPcsCertificate] Failed: {e}");
            return false;
        }
    };
    if root != cert.trace_commitment {
        eprintln!("[LeafPcsCertificate] Failed: commitment mismatch");
        return false;
    }

    if !verify_ood_proof(&cert.ood) {
        eprintln!("[LeafPcsCertificate] Failed: OOD STARK");
        return false;
    }
    if let Err(e) = verify_leaf_ood_step(proof, &cert.ood, cert.kind) {
        eprintln!("[LeafPcsCertificate] Failed: OOD bind: {e}");
        return false;
    }

    if let Err(e) = bind_fri_fold_with_groups(
        proof,
        &cert.fri_fold_ys,
        &cert.fri_folds,
        &cert.fri_fold_groups,
        trace_width,
    ) {
        eprintln!("[LeafPcsCertificate] Failed: FRI fold bind/groups: {e}");
        return false;
    }
    let (fold_ys_for_deep, _) = match super::fri_fold_m4c::resolve_fri_fold_steps_for_groups(
        proof,
        &cert.fri_fold_ys,
        &cert.fri_folds,
        &cert.fri_fold_groups,
        trace_width,
    ) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("[LeafPcsCertificate] Failed: FRI fold resolve: {e}");
            return false;
        }
    };
    let proven_queries = match fri_queries_from_proof(proof) {
        Ok(n) => n,
        Err(e) => {
            eprintln!("[LeafPcsCertificate] Failed: fri queries: {e}");
            return false;
        }
    };
    if cert.deep_ros.is_empty() && cert.deep_ro_traces.is_empty() {
        // Host-only DeepRo: the FriFold bind above covers DEEP for every quotient chunk.
    } else if cert.deep_ros.len() != proven_queries || cert.deep_ro_traces.len() != proven_queries {
        eprintln!("[LeafPcsCertificate] Failed: deep_ro count");
        return false;
    } else {
        for (i, deep) in cert.deep_ros.iter().enumerate() {
            if !verify_deep_ro_proof(deep) {
                eprintln!("[LeafPcsCertificate] Failed: DeepRo at {i}");
                return false;
            }
        }
        for (i, deep) in cert.deep_ro_traces.iter().enumerate() {
            if !verify_deep_ro_leaf_trace_proof(deep) {
                eprintln!("[LeafPcsCertificate] Failed: DeepRoLeafTrace at {i}");
                return false;
            }
        }
    }
    if cert.fri_val_mmcs.len() != proven_queries || cert.fri_chal_mmcs.len() != proven_queries {
        eprintln!("[LeafPcsCertificate] Failed: fri mmcs count");
        return false;
    }
    let mut mmcs_bundle = AggFriMmcsBundle {
        val: cert.fri_val_mmcs.clone(),
        chal: cert.fri_chal_mmcs.clone(),
    };
    if let Err(e) = super::fri_mmcs_m4c::hydrate_val_mmcs_siblings_from_proof(
        proof,
        &mut mmcs_bundle.val,
        trace_width,
    ) {
        eprintln!("[LeafPcsCertificate] Failed: hydrate val siblings: {e}");
        return false;
    }
    if let Err(e) = super::fri_mmcs_m4c::hydrate_chal_mmcs_siblings_from_proof(
        proof,
        &mut mmcs_bundle.chal,
        trace_width,
    ) {
        eprintln!("[LeafPcsCertificate] Failed: hydrate chal siblings: {e}");
        return false;
    }
    for (i, qp) in mmcs_bundle.val.iter().enumerate() {
        if !path_self_check_val(qp) {
            eprintln!("[LeafPcsCertificate] Failed: ValMmcs shape at {i}");
            return false;
        }
    }
    for (i, qp) in mmcs_bundle.chal.iter().enumerate() {
        if !path_self_check_chal(qp) {
            eprintln!("[LeafPcsCertificate] Failed: ChallengeMmcs shape at {i}");
            return false;
        }
    }

    // LDE rebuild skipped: merkle_fold is the query-0 ValMmcs trace path.
    if cert.merkle_fold != mmcs_bundle.val[0].trace_path {
        eprintln!("[LeafPcsCertificate] Failed: merkle_fold mismatch");
        return false;
    }

    if !cert.deep_ros.is_empty() {
        if let Err(e) = bind_deep_ro_leaf_bundle_to_proof(
            proof,
            &cert.deep_ros,
            &cert.deep_ro_traces,
            &fold_ys_for_deep,
            trace_width,
        ) {
            eprintln!("[LeafPcsCertificate] Failed: DeepRo bind: {e}");
            return false;
        }
    }
    if let Err(e) = bind_leaf_mmcs_with_groups(proof, &mmcs_bundle, &cert.mmcs_groups, trace_width)
    {
        eprintln!("[LeafPcsCertificate] Failed: FRI Mmcs bind: {e}");
        return false;
    }
    true
}

fn skip_cstr(buf: &[u8], offset: usize) -> Option<usize> {
    let end_rel = buf.get(offset..)?.iter().position(|&b| b == 0)?;
    Some(offset + end_rel + 1)
}

fn read_u32_le(buf: &[u8], offset: usize) -> Option<(u32, usize)> {
    let bytes = buf.get(offset..offset + 4)?;
    let mut raw = [0u8; 4];
    raw.copy_from_slice(bytes);
    Some((u32::from_le_bytes(raw), offset + 4))
}

fn plonky3_after_inner_marker(
    inner: &[u8],
    marker: &[u8],
    skip_cstrs: usize,
) -> Result<Vec<u8>, String> {
    let marker_pos = inner
        .windows(marker.len())
        .position(|w| w == marker)
        .ok_or_else(|| format!("missing inner marker {}", String::from_utf8_lossy(marker)))?;
    let mut cursor = marker_pos + marker.len();
    for _ in 0..skip_cstrs {
        cursor =
            skip_cstr(inner, cursor).ok_or_else(|| "truncated inner binding fields".to_string())?;
    }
    let (len, cursor) =
        read_u32_le(inner, cursor).ok_or_else(|| "truncated plonky3 length".to_string())?;
    let end = cursor + len as usize;
    inner
        .get(cursor..end)
        .map(|s| s.to_vec())
        .ok_or_else(|| "truncated plonky3 payload".to_string())
}

fn unitary_plonky3_from_child(child: &[u8]) -> Result<Vec<u8>, String> {
    let base = base_proof_without_aux_tails(base_proof_without_distribution_tail(child));
    let parsed = parse_leaf_binding(base).ok_or_else(|| "cannot parse leaf binding".to_string())?;
    let ctx = parsed_to_stark_context(&parsed);
    decode_proof_v2_plonky3_bytes(base, &ctx)
        .ok_or_else(|| "cannot decode leaf Plonky3 payload".to_string())
}

fn born_plonky3_from_child(child: &[u8]) -> Result<Vec<u8>, String> {
    let (_, tail_body) =
        parse_born_leaf_prefix(child).ok_or_else(|| "malformed Born leaf prefix".to_string())?;
    let born_inner =
        split_born_stark_tail(tail_body).ok_or_else(|| "missing Born zk tail".to_string())?;
    plonky3_after_inner_marker(born_inner, BORN_STARK_INNER_MARKER, 2)
}

fn marginal_inners_from_marginal_bundle(marginal_bundle: &[u8]) -> Result<Vec<&[u8]>, String> {
    let (witness_count, mut cursor) = read_u32_le(marginal_bundle, 0)
        .ok_or_else(|| "truncated marginal bundle header".to_string())?;
    // Each inner proof has at least its 4-byte length.
    if !crate::decode_bounds::count_fits(marginal_bundle, cursor, witness_count, 4) {
        return Err("marginal bundle count past its bytes".into());
    }
    let mut inners = Vec::with_capacity(witness_count as usize);
    for _ in 0..witness_count {
        let (inner_len, next) = read_u32_le(marginal_bundle, cursor)
            .ok_or_else(|| "truncated marginal inner length".to_string())?;
        cursor = next;
        let end = cursor + inner_len as usize;
        let inner = marginal_bundle
            .get(cursor..end)
            .ok_or_else(|| "truncated marginal inner proof".to_string())?;
        inners.push(inner);
        cursor = end;
    }
    if cursor != marginal_bundle.len() {
        return Err("trailing marginal bundle bytes".into());
    }
    Ok(inners)
}

fn traj_plonky3_payloads_from_child(child: &[u8]) -> Result<Vec<(LeafKind, Vec<u8>)>, String> {
    let (_, tail_body) = parse_trajectory_leaf_prefix(child)
        .ok_or_else(|| "malformed trajectory leaf prefix".to_string())?;
    let bundle = split_trajectory_stark_tail(tail_body)
        .ok_or_else(|| "missing trajectory zk tail".to_string())?;
    let (marginal_bundle, shot_inner) = split_shot_sampling_from_bundle(bundle)
        .ok_or_else(|| "malformed trajectory STARK bundle".to_string())?;

    let mut out = Vec::new();
    for inner in marginal_inners_from_marginal_bundle(marginal_bundle)? {
        let plonky3 = plonky3_after_inner_marker(inner, TRAJ_MARG_STARK_INNER_MARKER, 3)?;
        out.push((LeafKind::TrajMarginal, plonky3));
    }
    let shot_plonky3 = shot_plonky3_from_inner(shot_inner)?;
    out.push((LeafKind::ShotSampling, shot_plonky3));
    Ok(out)
}

fn shot_plonky3_from_inner(inner: &[u8]) -> Result<Vec<u8>, String> {
    let marker_pos = inner
        .windows(TRAJ_SHOT_STARK_INNER_MARKER.len())
        .position(|w| w == TRAJ_SHOT_STARK_INNER_MARKER)
        .ok_or_else(|| "missing shot sampling inner marker".to_string())?;
    let mut cursor = marker_pos + TRAJ_SHOT_STARK_INNER_MARKER.len();
    cursor =
        skip_cstr(inner, cursor).ok_or_else(|| "truncated shot trajectory digest".to_string())?;
    if inner.len() < cursor + 20 {
        return Err("truncated shot binding tail".into());
    }
    cursor += 8 + 8 + 4; // sample_seed, shots, event_count
    let (len, cursor) =
        read_u32_le(inner, cursor).ok_or_else(|| "truncated shot plonky3 length".to_string())?;
    let end = cursor + len as usize;
    inner
        .get(cursor..end)
        .map(|s| s.to_vec())
        .ok_or_else(|| "truncated shot plonky3 payload".to_string())
}

fn proof_from_plonky3(plonky3: &[u8]) -> Result<Proof<WqcStarkConfig>, String> {
    postcard::from_bytes(plonky3).map_err(|e| format!("postcard decode leaf proof: {e}"))
}

fn pcs_opening_from_plonky3(plonky3: &[u8], kind: LeafKind) -> Result<LeafPcsCertificate, String> {
    let proof = proof_from_plonky3(plonky3)?;
    let stmt = leaf_stmt_digest(kind, &proof)?;
    build_leaf_pcs_certificate(&proof, kind, stmt)
}

/// SHA3-256 of the concatenation of each certificate `stmt_digest` (multi-cert traj bundles).
pub fn leaf_bundle_stmt_digest(bundle: &LeafPcsBundle) -> [u8; 32] {
    let mut h = Sha3_256::new();
    for cert in &bundle.certs {
        h.update(cert.stmt_digest);
    }
    let dig = h.finalize();
    let mut out = [0u8; 32];
    out.copy_from_slice(&dig);
    out
}

fn leaf_pcs_cert_count_for_child(child: &[u8]) -> Result<usize, String> {
    if let Some((left, right)) = split_unitary_aux_compose(child) {
        return Ok(leaf_pcs_cert_count_for_child(left)? + leaf_pcs_cert_count_for_child(right)?);
    }
    if is_trajectory_leaf_proof(child) {
        return Ok(traj_plonky3_payloads_from_child(child)?.len());
    }
    // Born-only or unitary v2 leaf: one Circle STARK → one PCS cert.
    Ok(1)
}

/// Prefer RecAgg-embedded left+right leaf PCS on `leaf:unitary_*` composes (no re-prove).
fn try_bundle_from_unitary_aux_rec_agg(child: &[u8]) -> Result<Option<LeafPcsBundle>, String> {
    if !is_unitary_born_leaf_compose(child) && !is_unitary_trajectory_leaf_compose(child) {
        return Ok(None);
    }
    let Some((_, rec)) = super::prove::split_rec_tail(child) else {
        return Ok(None);
    };
    let Some(sides) = super::transcript_v6::parse_rec_agg_sides_v6(rec) else {
        return Ok(None);
    };
    let (Some(left), Some(right)) = (sides.left_leaf_bundle, sides.right_leaf_bundle) else {
        return Ok(None);
    };
    let mut certs = left.certs;
    certs.extend(right.certs);
    let bundle = LeafPcsBundle { certs };
    verify_leaf_pcs_bundle(child, &bundle)?;
    Ok(Some(bundle))
}

pub fn verify_leaf_pcs_bundle(child: &[u8], bundle: &LeafPcsBundle) -> Result<(), String> {
    if let Some((left, right)) = split_unitary_aux_compose(child) {
        let left_n = leaf_pcs_cert_count_for_child(left)?;
        let right_n = leaf_pcs_cert_count_for_child(right)?;
        if bundle.certs.len() != left_n + right_n {
            return Err(format!(
                "unitary_aux compose cert count {} != left({})+right({})",
                bundle.certs.len(),
                left_n,
                right_n
            ));
        }
        let left_bundle = LeafPcsBundle {
            certs: bundle.certs[..left_n].to_vec(),
        };
        let right_bundle = LeafPcsBundle {
            certs: bundle.certs[left_n..].to_vec(),
        };
        verify_leaf_pcs_bundle(left, &left_bundle)?;
        verify_leaf_pcs_bundle(right, &right_bundle)?;
        return Ok(());
    }

    if is_trajectory_leaf_proof(child) {
        let payloads = traj_plonky3_payloads_from_child(child)?;
        if payloads.len() != bundle.certs.len() {
            return Err(format!(
                "traj bundle cert count {} != payload count {}",
                bundle.certs.len(),
                payloads.len()
            ));
        }
        for ((kind, plonky3), cert) in payloads.into_iter().zip(&bundle.certs) {
            if cert.kind != kind {
                return Err(format!(
                    "traj cert kind mismatch: {:?} vs {:?}",
                    cert.kind, kind
                ));
            }
            let proof = proof_from_plonky3(&plonky3)?;
            if !verify_leaf_pcs_certificate(&proof, cert) {
                return Err("leaf PCS certificate self-check failed".into());
            }
        }
        return Ok(());
    }

    let plonky3 = if is_born_leaf_proof(child) {
        born_plonky3_from_child(child)?
    } else {
        unitary_plonky3_from_child(child)?
    };
    if bundle.certs.len() != 1 {
        return Err(format!(
            "expected one leaf cert, got {}",
            bundle.certs.len()
        ));
    }
    let proof = proof_from_plonky3(&plonky3)?;
    if !verify_leaf_pcs_certificate(&proof, &bundle.certs[0]) {
        return Err("leaf PCS certificate self-check failed".into());
    }
    Ok(())
}

/// Builds a leaf PCS bundle from a unitary / born / traj / unitary_aux-compose child wrapper.
pub fn build_leaf_pcs_bundle_from_child(child_bytes: &[u8]) -> Result<LeafPcsBundle, String> {
    if let Some(bundle) = try_bundle_from_unitary_aux_rec_agg(child_bytes)? {
        return Ok(bundle);
    }

    if let Some((left, right)) = split_unitary_aux_compose(child_bytes) {
        let mut left_bundle = build_leaf_pcs_bundle_from_child(left)?;
        let right_bundle = build_leaf_pcs_bundle_from_child(right)?;
        left_bundle.certs.extend(right_bundle.certs);
        verify_leaf_pcs_bundle(child_bytes, &left_bundle)?;
        return Ok(left_bundle);
    }

    if is_trajectory_leaf_proof(child_bytes) {
        let payloads = traj_plonky3_payloads_from_child(child_bytes)?;
        let mut certs = Vec::with_capacity(payloads.len());
        for (kind, plonky3) in payloads {
            certs.push(pcs_opening_from_plonky3(&plonky3, kind)?);
        }
        let bundle = LeafPcsBundle { certs };
        verify_leaf_pcs_bundle(child_bytes, &bundle)?;
        return Ok(bundle);
    }

    let (kind, plonky3) = if is_born_leaf_proof(child_bytes) {
        (LeafKind::Born, born_plonky3_from_child(child_bytes)?)
    } else {
        (LeafKind::Unitary, unitary_plonky3_from_child(child_bytes)?)
    };
    let cert = pcs_opening_from_plonky3(&plonky3, kind)?;
    let bundle = LeafPcsBundle { certs: vec![cert] };
    verify_leaf_pcs_bundle(child_bytes, &bundle)?;
    Ok(bundle)
}

/// Builds and encodes a standalone leaf PCS bundle for wire / compose prebuilt delivery.
pub fn build_encoded_leaf_pcs_bundle_from_child(child_bytes: &[u8]) -> Result<Vec<u8>, String> {
    let bundle = build_leaf_pcs_bundle_from_child(child_bytes)?;
    Ok(crate::plonky3_stark::recursion::encode_leaf_pcs_bundle_bytes(&bundle))
}

/// Re-prove collected Mmcs path statements with Poseidon2 groups (size benchmark helper).
pub fn benchmark_poseidon_mmcs_from_child(
    child_bytes: &[u8],
    ctx: &crate::transcript::StarkContext<'_>,
) -> Result<(usize, super::fri_mmcs_m4c::PoseidonMmcsBenchmarkReport), String> {
    let plonky3 = decode_proof_v2_plonky3_bytes(child_bytes, ctx)
        .ok_or_else(|| "decode plonky3 proof from child".to_string())?;
    let proof = proof_from_plonky3(&plonky3)?;
    let bundle = build_leaf_pcs_bundle_from_child(child_bytes)?;
    let pcs_len = crate::plonky3_stark::recursion::encode_leaf_pcs_bundle_bytes(&bundle).len();
    let cert = bundle.certs.first().ok_or("expected one leaf PCS cert")?;
    let trace_width = cert.trace_width as usize;
    // Siblings are stripped in the cert wire form; re-extract from the child proof for benchmarks.
    let mmcs_bundle = fri_mmcs_bundle_from_proof_drop_nested(&proof, trace_width)?;
    let stmts =
        super::fri_mmcs_m4c::collect_leaf_mmcs_group_statements(&proof, trace_width, &mmcs_bundle)?;
    let report = super::fri_mmcs_m4c::benchmark_poseidon_mmcs_groups(&stmts, &cert.mmcs_groups)?;
    Ok((pcs_len, report))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::plonky3_stark::generate_plonky3_proof;
    use crate::transcript::StarkContext;

    // The count sizes the list of inner proofs (16 bytes each): u32::MAX of
    // them is 64 GiB, which a host without it refuses by aborting.
    #[test]
    fn a_marginal_count_past_its_bytes_is_refused_before_allocating() {
        let mut bundle = u32::MAX.to_le_bytes().to_vec();
        bundle.extend_from_slice(&0u32.to_le_bytes());
        assert_eq!(
            marginal_inners_from_marginal_bundle(&bundle),
            Err("marginal bundle count past its bytes".to_string())
        );
        // As many empty inner proofs as the count names are read.
        let mut honest = 2u32.to_le_bytes().to_vec();
        honest.extend_from_slice(&0u32.to_le_bytes());
        honest.extend_from_slice(&0u32.to_le_bytes());
        assert_eq!(
            marginal_inners_from_marginal_bundle(&honest).map(|v| v.len()),
            Ok(2)
        );
    }

    #[test]
    #[ignore = "slow; local only — not run in CI"]
    fn unitary_leaf_pcs_certificate_low_security_roundtrip() {
        let ctx = StarkContext {
            circuit_id: "c-leaf",
            sub_task_id: "sub-leaf-pcs-low",
            node_id: "n1",
            slice_id: "0",
            output_hash: "out",
            terminal_statevector_digest: "",
            measurement_spec_hash: "",
            security_level: "low",
        };
        let trace = crate::trace_spec::idle_qubit0_trace();
        let transcript = generate_plonky3_proof(&ctx, &trace).expect("prove");
        let plonky3 = decode_proof_v2_plonky3_bytes(&transcript, &ctx).expect("decode");
        let proof: Proof<WqcStarkConfig> = postcard::from_bytes(&plonky3).expect("postcard");
        assert_eq!(
            fri_queries_from_proof(&proof).expect("n"),
            8,
            "low ladder must embed 8 FRI queries"
        );
        let kind = LeafKind::Unitary;
        let stmt = leaf_stmt_digest(kind, &proof).expect("stmt");
        // Local name avoids CodeQL /cert/ SensitiveData heuristic (PCS opening ≠ TLS).
        let pcs = build_leaf_pcs_certificate(&proof, kind, stmt).expect("pcs opening");
        assert_eq!(pcs.fri_val_mmcs.len(), 8);
        assert_eq!(pcs.fri_chal_mmcs.len(), 8);
        // Host-only DeepRo; matches! → bool barrier, avoids formatting PCS values (log sink).
        assert!(matches!(pcs.deep_ros.len(), 0));
        assert!(verify_leaf_pcs_certificate(&proof, &pcs));
        // Wire v6 / FriFold v2: digests + residual fold limbs omitted; decode must still verify.
        let wire = crate::plonky3_stark::recursion::transcript_v6::encode_leaf_pcs_bundle_bytes(
            &LeafPcsBundle {
                certs: vec![pcs.clone()],
            },
        );
        let decoded =
            crate::plonky3_stark::recursion::transcript_v6::decode_leaf_pcs_bundle_bytes(&wire)
                .expect("decode leaf pcs bundle");
        assert_eq!(decoded.certs.len(), 1);
        if decoded.certs[0].fri_fold_groups.fold_ys.is_some() {
            assert!(decoded.certs[0].fri_fold_ys.is_empty());
        }
        assert!(verify_leaf_pcs_certificate(&proof, &decoded.certs[0]));
    }

    #[test]
    #[ignore = "slow; local only — not run in CI"]
    fn unitary_leaf_pcs_certificate_roundtrip() {
        let ctx = StarkContext {
            circuit_id: "c-leaf",
            sub_task_id: "sub-leaf-pcs",
            node_id: "n1",
            slice_id: "0",
            output_hash: "out",
            terminal_statevector_digest: "",
            measurement_spec_hash: "",
            security_level: "",
        };
        let trace = crate::trace_spec::idle_qubit0_trace();
        let transcript = generate_plonky3_proof(&ctx, &trace).expect("prove");
        let plonky3 = decode_proof_v2_plonky3_bytes(&transcript, &ctx).expect("decode");
        let proof: Proof<WqcStarkConfig> = postcard::from_bytes(&plonky3).expect("postcard");
        let kind = LeafKind::Unitary;
        let stmt = leaf_stmt_digest(kind, &proof).expect("stmt");
        let cert = build_leaf_pcs_certificate(&proof, kind, stmt).expect("cert");
        assert_eq!(cert.trace_width as usize, UNITARY_TRACE_WIDTH);
        assert!(verify_leaf_pcs_certificate(&proof, &cert));
        assert!(
            cert.mmcs_groups.val_trace.is_empty()
                && cert.mmcs_groups.chal_commit.is_empty()
                && cert
                    .fri_val_mmcs
                    .iter()
                    .any(|q| !q.trace_siblings.is_empty()),
            "expected host-only Mmcs (empty groups, retained siblings)"
        );
        assert!(
            cert.fri_fold_groups.fold_ys.is_some(),
            "expected FriFold YX host marker"
        );
        assert!(
            !cert.fri_fold_groups.fold_xs_by_log_h.is_empty()
                || cert
                    .fri_fold_groups
                    .fold_ys
                    .as_ref()
                    .is_some_and(|g| g.kind == crate::plonky3_stark::recursion::FRI_FOLD_KIND_YX),
            "expected FriFold X groups or merged YX"
        );
        assert!(
            cert.fri_fold_ys.iter().all(|s| s.fold_stark.is_empty()),
            "expected stripped fold_y STARKs"
        );
        assert!(
            cert.fri_folds.iter().all(|s| s.fold_stark.is_empty()),
            "expected stripped fold_x STARKs"
        );

        let sizes = leaf_pcs_stark_sizes(&cert);
        println!(
            "[B5 size] unitary leaf PCS STARKs total={} bytes ({:.2} MiB); mmcs_groups={} fri_fold={} deep_ro={} ood={}",
            sizes.total,
            sizes.total as f64 / (1024.0 * 1024.0),
            sizes.mmcs_groups,
            sizes.fri_fold,
            sizes.deep_ro,
            sizes.ood,
        );

        let bundle = build_leaf_pcs_bundle_from_child(&transcript).expect("bundle");
        assert_eq!(bundle.certs.len(), 1);
        assert!(verify_leaf_pcs_certificate(&proof, &bundle.certs[0]));
    }

    #[test]
    #[ignore = "slow; local only — not run in CI"]
    fn born_leaf_plonky3_extract_and_ood() {
        use crate::distribution::DistributionSegment;
        use crate::plonky3_stark::generate_born_stark_proof;
        use crate::plonky3_stark::BornStarkContext;

        let inv_sqrt2 = 1.0f64 / 2.0f64.sqrt();
        let sv = vec![(inv_sqrt2, 0.0), (0.0, 0.0), (0.0, 0.0), (inv_sqrt2, 0.0)];
        let probs = vec![("00".into(), 0.5), ("11".into(), 0.5)];
        let binding = crate::distribution::BornBinding::from_specs(2, 2, &[(0, 0), (1, 1)], sv)
            .expect("bind");
        let segment = DistributionSegment {
            sample_seed: 42,
            shots: 128,
            measurement_spec_hash: "spec".into(),
            probability_digest: crate::distribution::calculate_probability_digest(&probs),
            probabilities: probs,
            born_binding: Some(binding),
        };
        let link = segment
            .born_binding
            .as_ref()
            .unwrap()
            .terminal_statevector_digest
            .clone();
        let born_ctx = BornStarkContext {
            sub_task_id: "sub-born-pcs",
            probability_digest: &segment.probability_digest,
            terminal_statevector_digest: &link,
            security_level: "",
        };
        let born_inner = generate_born_stark_proof(&born_ctx, &segment).expect("born prove");
        let leaf =
            crate::aggregation::encode_born_leaf("sub-born-pcs", &segment, Some(&born_inner));
        let plonky3 = born_plonky3_from_child(&leaf).expect("born plonky3");
        let proof = proof_from_plonky3(&plonky3).expect("proof");
        let stmt = leaf_stmt_digest(LeafKind::Born, &proof).expect("stmt");
        let cert = build_leaf_pcs_certificate(&proof, LeafKind::Born, stmt).expect("cert");
        assert!(verify_leaf_pcs_certificate(&proof, &cert));
    }

    /// An 8-qubit Born leaf at `ultra` (40 FRI queries) has more than 256 FriFold steps.
    /// Its host-only marker must still build, survive the wire and verify.
    #[test]
    fn born_leaf_ultra_frifold_marker_past_group_cap() {
        use crate::distribution::DistributionSegment;
        use crate::plonky3_stark::generate_born_stark_proof;
        use crate::plonky3_stark::recursion::transcript_v6::{
            decode_leaf_pcs_bundle_bytes, encode_leaf_pcs_bundle_bytes,
        };
        use crate::plonky3_stark::recursion::{FRI_FOLD_GROUP_MAX_STEPS, FRI_FOLD_KIND_YX};
        use crate::plonky3_stark::BornStarkContext;

        const N: u32 = 8;
        let dim = 1usize << N;
        let amp = 1.0f64 / (dim as f64).sqrt();
        let sv = vec![(amp, 0.0); dim];
        let probs = vec![("0".into(), 0.5), ("1".into(), 0.5)];
        let binding =
            crate::distribution::BornBinding::from_specs(N, 1, &[(0, 0)], sv).expect("bind");
        let segment = DistributionSegment {
            sample_seed: 7,
            shots: 1024,
            measurement_spec_hash: "spec".into(),
            probability_digest: crate::distribution::calculate_probability_digest(&probs),
            probabilities: probs,
            born_binding: Some(binding),
        };
        let link = segment
            .born_binding
            .as_ref()
            .unwrap()
            .terminal_statevector_digest
            .clone();
        let born_ctx = BornStarkContext {
            sub_task_id: "sub-born-ultra",
            probability_digest: &segment.probability_digest,
            terminal_statevector_digest: &link,
            security_level: "ultra",
        };
        let born_inner = generate_born_stark_proof(&born_ctx, &segment).expect("born prove");
        let leaf =
            crate::aggregation::encode_born_leaf("sub-born-ultra", &segment, Some(&born_inner));
        let plonky3 = born_plonky3_from_child(&leaf).expect("born plonky3");
        let proof = proof_from_plonky3(&plonky3).expect("proof");
        assert_eq!(fri_queries_from_proof(&proof).expect("n"), 40);
        let stmt = leaf_stmt_digest(LeafKind::Born, &proof).expect("stmt");
        let cert = build_leaf_pcs_certificate(&proof, LeafKind::Born, stmt).expect("cert");
        let marker = cert.fri_fold_groups.fold_ys.as_ref().expect("YX marker");
        assert_eq!(marker.kind, FRI_FOLD_KIND_YX);
        assert!(marker.group_stark.is_empty());
        assert!(marker.step_count as usize > FRI_FOLD_GROUP_MAX_STEPS);

        let wire = encode_leaf_pcs_bundle_bytes(&LeafPcsBundle {
            certs: vec![cert.clone()],
        });
        let decoded = decode_leaf_pcs_bundle_bytes(&wire).expect("decode leaf pcs bundle");
        assert_eq!(decoded.certs.len(), 1);
        assert!(verify_leaf_pcs_certificate(&proof, &decoded.certs[0]));
    }

    #[test]
    #[ignore = "slow; local only — leaf PCS prove + dual-bind verify (Poseidon ValMmcs)"]
    fn unitary_leaf_pcs_poseidon_mmcs_mode_roundtrip() {
        use crate::plonky3_stark::recursion::{
            mmcs_merkle_mode, MmcsMerkleMode, PCS_MMCS_HASH_ENV,
        };

        std::env::set_var(PCS_MMCS_HASH_ENV, "poseidon");
        let ctx = StarkContext {
            circuit_id: "c-leaf-poseidon",
            sub_task_id: "sub-leaf-pcs-poseidon",
            node_id: "n1",
            slice_id: "0",
            output_hash: "out",
            terminal_statevector_digest: "",
            measurement_spec_hash: "",
            security_level: "low",
        };
        let trace = crate::trace_spec::idle_qubit0_trace();
        let transcript = crate::plonky3_stark::generate_plonky3_proof(&ctx, &trace).expect("prove");
        let plonky3 = decode_proof_v2_plonky3_bytes(&transcript, &ctx).expect("decode");
        let proof = proof_from_plonky3(&plonky3).expect("postcard");
        let kind = LeafKind::Unitary;
        let stmt = leaf_stmt_digest(kind, &proof).expect("stmt");
        let cert = build_leaf_pcs_certificate(&proof, kind, stmt).expect("cert");
        assert_eq!(mmcs_merkle_mode(), MmcsMerkleMode::PoseidonNative);
        assert!(
            cert.mmcs_groups.val_trace.is_empty(),
            "expected host-only Mmcs (no Poseidon group STARK)"
        );
        assert!(verify_leaf_pcs_certificate(&proof, &cert));
        std::env::remove_var(PCS_MMCS_HASH_ENV);
    }

    /// Leaf certificates carry no DeepRo steps; the FriFold bind alone must reject opened
    /// values that do not match the committed polynomials. (A change to an opened value
    /// also moves the Fiat–Shamir challenges, so this pins the rejection, not its cause.)
    #[test]
    fn host_only_deep_ro_leaf_rejects_tampered_openings() {
        use crate::plonky3_stark::config::Challenge;
        use p3_field::PrimeCharacteristicRing;

        let ctx = StarkContext {
            circuit_id: "c-leaf",
            sub_task_id: "sub-leaf-deep",
            node_id: "n1",
            slice_id: "0",
            output_hash: "out",
            terminal_statevector_digest: "",
            measurement_spec_hash: "",
            security_level: "low",
        };
        let transcript =
            generate_plonky3_proof(&ctx, &crate::trace_spec::golden_h_q0_trace()).expect("prove");
        let plonky3 = decode_proof_v2_plonky3_bytes(&transcript, &ctx).expect("decode");
        let decode =
            || -> Proof<WqcStarkConfig> { postcard::from_bytes(&plonky3).expect("postcard") };
        let proof = decode();
        let kind = LeafKind::Unitary;
        let stmt = leaf_stmt_digest(kind, &proof).expect("stmt");
        let pcs = build_leaf_pcs_certificate(&proof, kind, stmt).expect("pcs opening");
        assert!(pcs.deep_ros.is_empty() && pcs.deep_ro_traces.is_empty());
        assert!(verify_leaf_pcs_certificate(&proof, &pcs));

        let width = proof.opened_values.trace_local.len();
        let fri_fold_bind = |p: &Proof<WqcStarkConfig>| {
            bind_fri_fold_with_groups(
                p,
                &pcs.fri_fold_ys,
                &pcs.fri_folds,
                &pcs.fri_fold_groups,
                width,
            )
        };
        assert!(fri_fold_bind(&proof).is_ok());

        let mut trace_local = decode();
        trace_local.opened_values.trace_local[0] += Challenge::ONE;
        let mut trace_next = decode();
        trace_next
            .opened_values
            .trace_next
            .as_mut()
            .expect("trace_next")[0] += Challenge::ONE;
        let mut quotient = decode();
        let last = quotient.opened_values.quotient_chunks.len() - 1;
        assert!(last > 0, "fixture should have a multi-chunk quotient");
        quotient.opened_values.quotient_chunks[last][0] += Challenge::ONE;
        for bad in [trace_local, trace_next, quotient] {
            assert!(fri_fold_bind(&bad).is_err());
            assert!(!verify_leaf_pcs_certificate(&bad, &pcs));
        }
    }
}
