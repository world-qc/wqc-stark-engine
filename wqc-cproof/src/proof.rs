//! Proof jobs (zk-STARK.md §6.8, Appendix B.8), the bounds on the primes, and the recovery of
//! `X` by the Chinese remainder theorem.

use num_bigint::{BigInt, BigUint, Sign};
use num_traits::{One, Zero};

use crate::chain::{self, Chain, Transcript};
use crate::field::{primes, Field, E, X};
use crate::net::Network;
use crate::tree::{IntLeaf, Plan, B};
use crate::Error;

/// The job layout's marker.
pub const MARKER: &[u8] = b"_WQC_CPROOF_V1_";

/// Largest non-adaptive error a task may have, as log2.
pub const MAX_EPS_LOG2: f64 = -64.0;

/// The fields of a job's dispatch the proof commits to.
#[derive(Clone, Debug)]
pub struct JobId<'a> {
    pub sub_task_id: &'a [u8],
    pub task_id: &'a [u8],
    pub slice_id: &'a [u8],
    pub m: u16,
    pub j_first: u16,
    pub j_count: u16,
}

impl JobId<'_> {
    fn check(&self) -> Result<(), Error> {
        if self.j_count == 0 || self.j_first as u32 + self.j_count as u32 > self.m as u32 {
            return Err(Error::Invalid(format!(
                "primes {}..+{} of m = {}",
                self.j_first, self.j_count, self.m
            )));
        }
        if self.m as usize > primes().len() {
            return Err(Error::Invalid(format!(
                "m = {} exceeds the prime pool",
                self.m
            )));
        }
        Ok(())
    }
}

/// `B_shape = (b + 1)·R + L/2`.
pub fn shape_bits(plan: &Plan) -> u64 {
    (B as u64 + 1) * plan.rounded_count() as u64 + plan.leaf_legs() as u64 / 2
}

/// `B` from a slice's merged leaves: `Σ_rounded ⌈log2 max(|re| + |im|)⌉ + L/2`.
pub fn value_bits(leaves: &[IntLeaf]) -> u64 {
    let legs: usize = leaves.iter().map(|l| l.legs.len()).sum();
    leaves
        .iter()
        .filter(|l| l.rounded)
        .map(|l| l.bound_bits() as u64)
        .sum::<u64>()
        + legs as u64 / 2
}

/// The least `m` with `Π_{j<m} p_j ≥ 2^(bits + 2)`, or `None` when the pool falls short.
pub fn primes_for(bits: u64) -> Option<usize> {
    let need = bits + 2;
    let mut prod = BigUint::one();
    for (m, &p) in primes().iter().enumerate() {
        // prod ≥ 2^need ⟺ its bit length exceeds need.
        if prod.bits() > need {
            return Some(m);
        }
        prod *= p;
    }
    (prod.bits() > need).then_some(primes().len())
}

/// Whether `Π_{j<m} p_j ≥ 2^(bits + 2)`.
pub fn primes_cover(m: usize, bits: u64) -> bool {
    let prod = primes()[..m].iter().fold(BigUint::one(), |acc, &p| acc * p);
    prod.bits() > bits + 2
}

/// log2 of the task's non-adaptive error: `slices · 2m · 2·Σ|S| / p_{m−1}^5`.
pub fn eps_log2(plan: &Plan, m: usize) -> f64 {
    let slices = (plan.sliced.len() as f64).exp2();
    let p = primes()[m - 1] as f64;
    (slices * 2.0 * m as f64 * 2.0 * plan.rounds() as f64).log2() - 5.0 * p.log2()
}

/// `e = b·R + Σ s` of a slice: the amplitude is `X / 2^e`.
pub fn exponent(leaves: &[IntLeaf]) -> i64 {
    leaves
        .iter()
        .filter(|l| l.rounded)
        .map(|l| B as i64 + l.scale)
        .sum()
}

fn chain_len(plan: &Plan) -> usize {
    4 + plan.rounds() * 2 * E * 4 + plan.joins.len() * 2 * E * 4
}

/// Bytes one prime adds to a job: its two chains.
pub fn prime_bytes(plan: &Plan) -> usize {
    2 * chain_len(plan)
}

/// A job's length in B.8 bytes.
pub fn job_len(plan: &Plan, id: &JobId) -> usize {
    id.sub_task_id.len()
        + MARKER.len()
        + id.task_id.len()
        + id.slice_id.len()
        + 2
        + 32
        + 6
        + id.j_count as usize * prime_bytes(plan)
}

fn header(id: &JobId, tree_hash: &[u8; 32]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(id.sub_task_id);
    out.extend_from_slice(MARKER);
    out.extend_from_slice(id.task_id);
    out.push(0);
    out.extend_from_slice(id.slice_id);
    out.push(0);
    out.extend_from_slice(tree_hash);
    out.extend_from_slice(&id.m.to_le_bytes());
    out.extend_from_slice(&id.j_first.to_le_bytes());
    out.extend_from_slice(&id.j_count.to_le_bytes());
    out
}

fn push_x(out: &mut Vec<u8>, x: &X) {
    for v in x {
        out.extend_from_slice(&(*v as u32).to_le_bytes());
    }
}

/// Proves a job: every chain of its primes, each under `+ι` then `−ι`, as B.8 bytes. `stop`
/// is asked before each chain; when it answers true the job ends with [`Error::Stopped`].
pub fn prove_job(
    net: &Network,
    plan: &Plan,
    tree_hash: &[u8; 32],
    values: &[u8],
    id: &JobId,
    stop: &dyn Fn() -> bool,
) -> Result<Vec<u8>, Error> {
    id.check()?;
    let leaves = plan.merged_leaves(net, values)?;
    let mut out = header(id, tree_hash);
    for j in id.j_first..id.j_first + id.j_count {
        let f = Field::new(primes()[j as usize]);
        for map in 0u8..2 {
            if stop() {
                return Err(Error::Stopped);
            }
            let sigma = if map == 0 { f.iota } else { f.p - f.iota };
            let res: Vec<Vec<f64>> = leaves
                .iter()
                .map(|l| chain::leaf_residues(&f, sigma, &l.re, &l.im))
                .collect();
            let (vals, layouts) = chain::forward(&f, plan, res);
            let mut tr = Transcript::new(id.task_id, id.slice_id, tree_hash, id.m, j, map);
            let c = chain::prove(&f, plan, &vals, &layouts, &mut tr);
            out.extend_from_slice(&(c.root as u32).to_le_bytes());
            for x in &c.msgs {
                push_x(&mut out, x);
            }
        }
    }
    Ok(out)
}

/// What a verified job gives: each prime's residues of `X` under `+ι` and `−ι`, and the slice's
/// exponent `e`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Verified {
    pub residues: Vec<(u64, u64)>,
    pub exponent: i64,
}

/// Verifies a job against the plan, the slice and the dispatch. Refuses an `m` other than the
/// shape bound's, primes that do not cover the slice's value bound, and a task over the error
/// limit.
pub fn verify_job(
    net: &Network,
    plan: &Plan,
    tree_hash: &[u8; 32],
    values: &[u8],
    id: &JobId,
    proof: &[u8],
) -> Result<Verified, Error> {
    id.check()?;
    let m = primes_for(shape_bits(plan))
        .ok_or_else(|| Error::Invalid("the prime pool falls short".into()))?;
    if m != id.m as usize {
        return Err(Error::Refused(format!(
            "m = {}, the shape bound needs {m}",
            id.m
        )));
    }
    if eps_log2(plan, m) > MAX_EPS_LOG2 {
        return Err(Error::Refused("the task's error exceeds 2^-64".into()));
    }
    let leaves = plan.merged_leaves(net, values)?;
    if !primes_cover(m, value_bits(&leaves)) {
        return Err(Error::Refused(
            "the primes do not cover the value bound".into(),
        ));
    }
    let head = header(id, tree_hash);
    let per = chain_len(plan);
    if proof.len() != job_len(plan, id) {
        return Err(Error::Refused(
            "the job's length does not match its tree".into(),
        ));
    }
    if proof[..head.len()] != head[..] {
        return Err(Error::Refused(
            "the job's header does not match the dispatch".into(),
        ));
    }
    let mut rd = &proof[head.len()..];
    let mut u32_at = || -> u64 {
        let v = u32::from_le_bytes(rd[..4].try_into().unwrap());
        rd = &rd[4..];
        v as u64
    };
    let mut residues = Vec::with_capacity(id.j_count as usize);
    for j in id.j_first..id.j_first + id.j_count {
        let f = Field::new(primes()[j as usize]);
        let mut roots = [0u64; 2];
        for map in 0u8..2 {
            let sigma = if map == 0 { f.iota } else { f.p - f.iota };
            let root = u32_at();
            let n = (per - 4) / (E * 4);
            let msgs: Vec<X> = (0..n).map(|_| std::array::from_fn(|_| u32_at())).collect();
            let c = Chain { root, msgs };
            let res: Vec<Vec<f64>> = leaves
                .iter()
                .map(|l| chain::leaf_residues(&f, sigma, &l.re, &l.im))
                .collect();
            let mut tr = Transcript::new(id.task_id, id.slice_id, tree_hash, id.m, j, map);
            chain::verify(&f, plan, &res, &c, &mut tr)
                .map_err(|e| Error::Refused(format!("prime {j}, map {map}: {e}")))?;
            roots[map as usize] = root;
        }
        residues.push((roots[0], roots[1]));
    }
    Ok(Verified {
        residues,
        exponent: exponent(&leaves),
    })
}

/// `X` from every prime's residues under `+ι` and `−ι`: `(Re X, Im X)`.
pub fn recover(residues: &[(u64, u64)]) -> Result<(BigInt, BigInt), Error> {
    if residues.is_empty() || residues.len() > primes().len() {
        return Err(Error::Invalid("no residues, or more than the pool".into()));
    }
    let mut parts = [
        (BigUint::zero(), BigUint::one()),
        (BigUint::zero(), BigUint::one()),
    ];
    for (j, &(rp, rm)) in residues.iter().enumerate() {
        let f = Field::new(primes()[j]);
        if rp >= f.p || rm >= f.p {
            return Err(Error::Invalid(format!("residue of prime {j} out of range")));
        }
        let inv2 = f.inv(2);
        // X(ι) = A + ιB, X(−ι) = A − ιB.
        let a = (rp + rm) % f.p * inv2 % f.p;
        let b = (rp + f.p - rm) % f.p * f.inv(2 * f.iota % f.p) % f.p;
        for (part, r) in parts.iter_mut().zip([a, b]) {
            let (x, modulus) = part;
            let pb = BigUint::from(f.p);
            let xm = (&*x % &pb).to_u64_digits().first().copied().unwrap_or(0);
            let mm = (&*modulus % &pb)
                .to_u64_digits()
                .first()
                .copied()
                .unwrap_or(0);
            let t = (r + f.p - xm) % f.p * f.inv(mm) % f.p;
            *x += &*modulus * t;
            *modulus *= f.p;
        }
    }
    let signed = |(x, modulus): (BigUint, BigUint)| -> BigInt {
        if &x * 2u32 > modulus {
            BigInt::from_biguint(Sign::Plus, x) - BigInt::from_biguint(Sign::Plus, modulus)
        } else {
            BigInt::from_biguint(Sign::Plus, x)
        }
    };
    let [a, b] = parts;
    Ok((signed(a), signed(b)))
}
