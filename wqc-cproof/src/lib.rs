//! Exact contraction proof of network trees (zk-STARK.md §6.8).
//!
//! A task's amplitude is defined as a canonical value `X / 2^e`: `X` is the exact Gaussian
//! integer contraction of the proof tree's merged leaves, built in integers from the signed
//! circuit ([`tree`]). A proof job proves `X` modulo some of the primes below 2^21, each
//! under both maps `i ↦ ±ι`, with one sumcheck chain over the tree above the cut ([`chain`]),
//! in the layout of Appendix B.8 ([`proof`]). The verifier rebuilds the leaves, checks every
//! chain and, once a slice's jobs cover its `m` primes, recovers `X` ([`proof::recover`]).
//!
//! [`Setup`] reads a dispatch's circuit and proof tree once; its methods plan, prove and
//! verify jobs on it.

pub mod chain;
pub mod field;
pub mod net;
pub mod proof;
pub mod tree;
pub mod wire;

use std::fmt;

pub use proof::{recover, JobId, Verified};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    /// The circuit, the tree or the job's fields cannot be read as a proof job.
    Invalid(String),
    /// A proof that does not verify, or a dispatch the bounds refuse.
    Refused(String),
    /// The whole tree is one merged leaf: there is no join to prove, and the verifier builds the
    /// value itself. Such a tree stays on the quorum (zk-STARK.md §6.8, Which trees).
    NoJoin,
    /// The prover's caller asked it to stop.
    Stopped,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Invalid(m) => write!(f, "invalid: {m}"),
            Error::Refused(m) => write!(f, "refused: {m}"),
            Error::NoJoin => write!(f, "no join: the whole tree is one merged leaf"),
            Error::Stopped => write!(f, "stopped"),
        }
    }
}

impl std::error::Error for Error {}

/// What the orchestrator plans a task's proof by, from the tree's shape alone.
#[derive(Clone, Debug, PartialEq)]
pub struct Shape {
    /// Merged leaves, and how many of them are rounded (`R`).
    pub leaves: usize,
    pub rounded: usize,
    /// `L`: legs of all merged leaves.
    pub leaf_legs: usize,
    /// `B_shape`, and the primes it needs (`None` when the pool falls short).
    pub shape_bits: u64,
    pub m: Option<usize>,
    /// Sumcheck rounds of one chain (`Σ |S|`).
    pub rounds: usize,
    /// log2 of the task's non-adaptive error, with `m` primes (`None` without `m`).
    pub eps_log2: Option<f64>,
    /// One pass above the cut: entries read and written, and multiply-adds.
    pub above_t: f64,
    pub above_f: f64,
    /// Multiply-adds inside the merged leaves (built once a job).
    pub leaf_flops: f64,
    /// Bytes a prover holds for one chain, and its peak with one join's working copies.
    pub stored_bytes: f64,
    pub peak_bytes: f64,
    /// Most legs of a merged leaf.
    pub max_leaf_legs: usize,
    /// Bytes one prime adds to a job.
    pub prime_bytes: usize,
}

/// A dispatch's network and proof tree, read once.
pub struct Setup {
    pub net: net::Network,
    pub tree: wire::ProofTree,
    pub plan: tree::Plan,
    pub tree_hash: [u8; 32],
}

impl Setup {
    pub fn new(qubits: usize, circuit_json: &str, tree_json: &str) -> Result<Self, Error> {
        let gates = wire::parse_circuit(circuit_json)?;
        let net = net::Network::build(qubits, gates)?;
        let tree = wire::ProofTree::parse(tree_json)?;
        let plan = tree::Plan::new(&net, &tree)?;
        let tree_hash = tree.hash();
        Ok(Self {
            net,
            tree,
            plan,
            tree_hash,
        })
    }

    pub fn shape(&self) -> Shape {
        let p = &self.plan;
        let shape_bits = proof::shape_bits(p);
        let m = proof::primes_for(shape_bits);
        let (above_t, above_f) = p.above_cost();
        Shape {
            leaves: p.leaves(),
            rounded: p.rounded_count(),
            leaf_legs: p.leaf_legs(),
            shape_bits,
            m,
            rounds: p.rounds(),
            eps_log2: m.map(|m| proof::eps_log2(p, m)),
            above_t,
            above_f,
            leaf_flops: p.leaf_flops,
            stored_bytes: p.stored_bytes(),
            peak_bytes: p.peak_bytes(),
            max_leaf_legs: p.legs[..p.leaves()]
                .iter()
                .map(|l| l.len())
                .max()
                .unwrap_or(0),
            prime_bytes: proof::prime_bytes(p),
        }
    }

    /// Proves a job for the slice whose sliced edges take `values`.
    pub fn prove_job(&self, values: &[u8], id: &JobId) -> Result<Vec<u8>, Error> {
        proof::prove_job(&self.net, &self.plan, &self.tree_hash, values, id, &|| {
            false
        })
    }

    /// [`Self::prove_job`], asking `stop` before each chain.
    pub fn prove_job_until(
        &self,
        values: &[u8],
        id: &JobId,
        stop: &dyn Fn() -> bool,
    ) -> Result<Vec<u8>, Error> {
        proof::prove_job(&self.net, &self.plan, &self.tree_hash, values, id, stop)
    }

    /// Verifies a job for the slice whose sliced edges take `values`.
    pub fn verify_job(&self, values: &[u8], id: &JobId, proof: &[u8]) -> Result<Verified, Error> {
        proof::verify_job(&self.net, &self.plan, &self.tree_hash, values, id, proof)
    }
}

/// `(T, F)` of one pass of a whole tree (the quorum's), with no cut.
pub fn tree_pass_cost(
    qubits: usize,
    circuit_json: &str,
    tree_json: &str,
) -> Result<(f64, f64), Error> {
    let gates = wire::parse_circuit(circuit_json)?;
    let net = net::Network::build(qubits, gates)?;
    let tree = wire::ProofTree::parse(tree_json)?;
    tree::pass_cost(&net, &tree)
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_traits::ToPrimitive;
    use wire::Operand;

    /// A complex tensor in f64, contracted with the plan's leg rule.
    #[derive(Clone)]
    struct CT {
        legs: Vec<u32>,
        re: Vec<f64>,
        im: Vec<f64>,
    }

    fn join(a: &CT, b: &CT) -> CT {
        let (s, fa, fb) = tree::split(&a.legs, &b.legs);
        let legs: Vec<u32> = fa.iter().chain(&fb).copied().collect();
        let n = 1usize << legs.len();
        let (mut re, mut im) = (vec![0.0; n], vec![0.0; n]);
        let idx = |legs_t: &[u32], vals: &dyn Fn(u32) -> usize| -> usize {
            legs_t.iter().enumerate().map(|(k, &l)| vals(l) << k).sum()
        };
        for c in 0..n {
            for si in 0..1usize << s.len() {
                let val = |l: u32| -> usize {
                    if let Some(k) = legs.iter().position(|&x| x == l) {
                        (c >> k) & 1
                    } else {
                        (si >> s.iter().position(|&x| x == l).unwrap()) & 1
                    }
                };
                let (ia, ib) = (idx(&a.legs, &val), idx(&b.legs, &val));
                re[c] += a.re[ia] * b.re[ib] - a.im[ia] * b.im[ib];
                im[c] += a.re[ia] * b.im[ib] + a.im[ia] * b.re[ib];
            }
        }
        CT { legs, re, im }
    }

    /// The whole tree in f64 from the network's leaf values: the amplitude of one slice.
    fn amplitude(s: &Setup, values: &[u8]) -> (f64, f64) {
        let fixed: Vec<(u32, u8)> = s
            .tree
            .sliced
            .iter()
            .copied()
            .zip(values.iter().copied())
            .collect();
        let mut done: Vec<CT> = Vec::new();
        let leaf = |op: Operand, done: &Vec<CT>| -> CT {
            match op {
                Operand::Node(j) => done[j as usize].clone(),
                op => {
                    let v = s.net.leaf_values(op).unwrap();
                    let sc = (v.exp as f64).exp2();
                    let (legs, re) = net::restrict(&v.legs, &v.re, &fixed);
                    let (_, im) = net::restrict(&v.legs, &v.im, &fixed);
                    CT {
                        legs,
                        re: re.iter().map(|&x| x as f64 * sc).collect(),
                        im: im.iter().map(|&x| x as f64 * sc).collect(),
                    }
                }
            }
        };
        for n in &s.tree.nodes {
            let c = join(&leaf(n.left, &done), &leaf(n.right, &done));
            done.push(c);
        }
        let r = done.last().unwrap();
        (r.re[0], r.im[0])
    }

    /// The tree above the cut in f64 from the merged leaves: `X / 2^e` up to f64 rounding.
    fn above(s: &Setup, values: &[u8]) -> (f64, f64) {
        let leaves = s.plan.merged_leaves(&s.net, values).unwrap();
        let mut t: Vec<CT> = leaves
            .iter()
            .map(|l| {
                let sc = if l.rounded {
                    (-(tree::B as f64 + l.scale as f64)).exp2()
                } else {
                    1.0
                };
                CT {
                    legs: l.legs.clone(),
                    re: l.re.iter().map(|&x| x as f64 * sc).collect(),
                    im: l.im.iter().map(|&x| x as f64 * sc).collect(),
                }
            })
            .collect();
        for &(a, b) in &s.plan.joins {
            let c = join(&t[a], &t[b]);
            t.push(c);
        }
        let r = t.last().unwrap();
        (r.re[0], r.im[0])
    }

    fn setup_k(qubits: usize, circuit: &str, tree: &str, k: usize) -> Setup {
        let gates = wire::parse_circuit(circuit).unwrap();
        let net = net::Network::build(qubits, gates).unwrap();
        let tree = wire::ProofTree::parse(tree).unwrap();
        let plan = tree::Plan::with_k(&net, &tree, k).unwrap();
        let tree_hash = tree.hash();
        Setup {
            net,
            tree,
            plan,
            tree_hash,
        }
    }

    const CIRCUIT: &str = r#"[
        {"type":"H","params":0},{"type":"H","params":1},{"type":"RX","params":[2,0.3]},
        {"type":"CNOT","params":[0,3]},{"type":"T","params":1},{"type":"CZ","params":[1,4]},
        {"type":"RY","params":[3,0.7]},{"type":"CNOT","params":[2,0]},{"type":"S","params":4},
        {"type":"RZ","params":[0,1.1]},{"type":"Y","params":2},{"type":"CZ","params":[3,2]},
        {"type":"H","params":4},{"type":"CNOT","params":[4,1]},{"type":"H","params":0},
        {"type":"T","params":3},{"type":"X","params":1},{"type":"RX","params":[4,2.0]}
    ]"#;

    /// A left-deep tree over the ket0s, the gates (gate 5 as halves) and the bra0s.
    fn left_deep(sliced: &[u32]) -> String {
        let mut ops: Vec<String> = (0..5).map(|w| format!(r#"{{"ket0":{w}}}"#)).collect();
        for g in 0..18 {
            if g == 5 {
                ops.push(r#"{"control":5}"#.into());
                ops.push(r#"{"target":5}"#.into());
            } else {
                ops.push(format!(r#"{{"gate":{g}}}"#));
            }
        }
        ops.extend((0..5).map(|w| format!(r#"{{"bra0":{w}}}"#)));
        let mut nodes = vec![format!(
            r#"{{"op":"contract","left":{},"right":{}}}"#,
            ops[0], ops[1]
        )];
        for (i, op) in ops[2..].iter().enumerate() {
            nodes.push(format!(
                r#"{{"op":"contract","left":{{"node":{i}}},"right":{op}}}"#
            ));
        }
        let sl: Vec<String> = sliced.iter().map(|e| e.to_string()).collect();
        format!(
            r#"{{"kind":"network","nodes":[{}],"sliced":[{}]}}"#,
            nodes.join(","),
            sl.join(",")
        )
    }

    fn prove_all(s: &Setup, values: &[u8]) -> (BigIntPair, i64) {
        let m = s.shape().m.unwrap() as u16;
        let mut residues = Vec::new();
        let mut exponent = None;
        // Two jobs, to cover j_first > 0.
        let half = m / 2;
        for (j_first, j_count) in [(0, half), (half, m - half)] {
            let id = JobId {
                sub_task_id: b"sub-1",
                task_id: b"task-1",
                slice_id: b"slice-0",
                m,
                j_first,
                j_count,
            };
            let bytes = s.prove_job(values, &id).unwrap();
            let v = s.verify_job(values, &id, &bytes).unwrap();
            residues.extend(v.residues);
            exponent = Some(v.exponent);
        }
        (recover(&residues).unwrap(), exponent.unwrap())
    }

    type BigIntPair = (num_bigint::BigInt, num_bigint::BigInt);

    fn value((x, e): (BigIntPair, i64)) -> (f64, f64) {
        let sc = (-(e as f64)).exp2();
        (x.0.to_f64().unwrap() * sc, x.1.to_f64().unwrap() * sc)
    }

    fn close(a: (f64, f64), b: (f64, f64), tol: f64) -> bool {
        (a.0 - b.0).abs() <= tol && (a.1 - b.1).abs() <= tol
    }

    #[test]
    fn proves_verifies_and_recovers_x() {
        let s = setup_k(5, CIRCUIT, &left_deep(&[]), 4);
        let shape = s.shape();
        assert!(shape.rounded > 0 && shape.rounds > 0, "{shape:?}");
        let got = value(prove_all(&s, &[]));
        let canon = above(&s, &[]);
        assert!(
            close(
                got,
                canon,
                1e-12 * canon.0.abs().max(canon.1.abs()).max(1e-3)
            ),
            "{got:?} {canon:?}"
        );
        let amp = amplitude(&s, &[]);
        assert!(close(got, amp, 1e-5), "{got:?} {amp:?}");
    }

    #[test]
    fn slices_sum_to_the_amplitude() {
        let whole = setup_k(5, CIRCUIT, &left_deep(&[]), 4);
        let amp = amplitude(&whole, &[]);
        // Edge 8 (gate 3's output on wire 0) and edge 12 (gate 5's output on wire 4, a half's leg).
        let s = setup_k(5, CIRCUIT, &left_deep(&[8, 12]), 4);
        let mut sum = (0.0, 0.0);
        for v in 0..4u8 {
            let values = [v & 1, v >> 1];
            let got = value(prove_all(&s, &values));
            sum = (sum.0 + got.0, sum.1 + got.1);
        }
        assert!(close(sum, amp, 1e-5), "{sum:?} {amp:?}");
    }

    #[test]
    fn a_tree_that_is_one_merged_leaf_has_no_join() {
        // No tensor of a left-deep tree over 5 wires has more than 16 legs.
        assert!(matches!(
            Setup::new(5, CIRCUIT, &left_deep(&[])),
            Err(Error::NoJoin)
        ));
    }

    #[test]
    fn rejects_a_tree_that_drops_a_component() {
        // Wire 5 has only its own H: a tree over wires 0 to 4 closes without it.
        let circuit = CIRCUIT.replacen(r#"[4,2.0]}"#, r#"[4,2.0]},{"type":"H","params":5}"#, 1);
        let gates = wire::parse_circuit(&circuit).unwrap();
        assert_eq!(gates.len(), 19);
        let net = net::Network::build(6, gates).unwrap();
        let tree = wire::ProofTree::parse(&left_deep(&[])).unwrap();
        assert!(matches!(
            tree::Plan::with_k(&net, &tree, 4),
            Err(Error::Invalid(m)) if m.contains("not in the tree")
        ));
    }

    #[test]
    fn rejects_tampering() {
        let s = setup_k(5, CIRCUIT, &left_deep(&[]), 4);
        let m = s.shape().m.unwrap() as u16;
        let id = JobId {
            sub_task_id: b"sub-1",
            task_id: b"task-1",
            slice_id: b"slice-0",
            m,
            j_first: 0,
            j_count: 1,
        };
        let bytes = s.prove_job(&[], &id).unwrap();
        assert!(s.verify_job(&[], &id, &bytes).is_ok());
        let head = proof::job_len(
            &s.plan,
            &JobId {
                j_count: 0,
                ..id.clone()
            },
        );
        // Every message word: the root, a round message, the last a, b of the second map.
        for at in [head, head + 4, head + 40, bytes.len() - 4, bytes.len() - 24] {
            let mut t = bytes.clone();
            t[at] ^= 1;
            assert!(s.verify_job(&[], &id, &t).is_err(), "byte {at}");
        }
        let mut long = bytes.clone();
        long.push(0);
        assert!(s.verify_job(&[], &id, &long).is_err());
        let other = JobId {
            task_id: b"task-2",
            ..id.clone()
        };
        assert!(s.verify_job(&[], &other, &bytes).is_err());
        let wrong_m = JobId {
            m: m + 1,
            ..id.clone()
        };
        assert!(s.prove_job(&[], &wrong_m).is_ok());
        assert!(matches!(
            s.verify_job(&[], &wrong_m, &bytes),
            Err(Error::Refused(_))
        ));
    }

    /// One job of one prime on a 22-qubit left-deep tree, timed against the spike's cost model
    /// (`cargo test --release -p wqc-cproof -- --ignored --nocapture`).
    #[test]
    #[ignore]
    fn time_one_prime() {
        let q = 22usize;
        let mut gates = Vec::new();
        let mut seed = 12345u64;
        let mut rnd = |n: u64| {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (seed >> 33) % n
        };
        for _ in 0..60 {
            let a = rnd(q as u64);
            let b = (a + 1 + rnd(q as u64 - 1)) % q as u64;
            gates.push(match rnd(4) {
                0 => format!(r#"{{"type":"H","params":{a}}}"#),
                1 => format!(r#"{{"type":"RZ","params":[{a},0.37]}}"#),
                2 => format!(r#"{{"type":"CNOT","params":[{a},{b}]}}"#),
                _ => format!(r#"{{"type":"RX","params":[{a},1.3]}}"#),
            });
        }
        let circuit = format!("[{}]", gates.join(","));
        let mut ops: Vec<String> = (0..q).map(|w| format!(r#"{{"ket0":{w}}}"#)).collect();
        ops.extend((0..gates.len()).map(|g| format!(r#"{{"gate":{g}}}"#)));
        ops.extend((0..q).map(|w| format!(r#"{{"bra0":{w}}}"#)));
        let mut nodes = vec![format!(
            r#"{{"op":"contract","left":{},"right":{}}}"#,
            ops[0], ops[1]
        )];
        for (i, op) in ops[2..].iter().enumerate() {
            nodes.push(format!(
                r#"{{"op":"contract","left":{{"node":{i}}},"right":{op}}}"#
            ));
        }
        let tree = format!(r#"{{"kind":"network","nodes":[{}]}}"#, nodes.join(","));
        let s = Setup::new(q, &circuit, &tree).unwrap();
        let shape = s.shape();
        let id = JobId {
            sub_task_id: b"sub",
            task_id: b"task",
            slice_id: b"slice",
            m: shape.m.unwrap() as u16,
            j_first: 0,
            j_count: 1,
        };
        let t0 = std::time::Instant::now();
        let bytes = s.prove_job(&[], &id).unwrap();
        let prove = t0.elapsed().as_secs_f64();
        let t0 = std::time::Instant::now();
        s.verify_job(&[], &id, &bytes).unwrap();
        let verify = t0.elapsed().as_secs_f64();
        // Two maps of one prime; the spike's M1 model for one residue contraction.
        let model = 2.0 * (4.4e-9 * shape.above_t + 0.012e-9 * shape.above_f);
        eprintln!(
            "T={:.3e} F={:.3e} m={:?} prove={prove:.3}s verify={verify:.3}s model(contraction)={model:.3}s ratio={:.2}",
            shape.above_t,
            shape.above_f,
            shape.m,
            prove / model
        );
    }
}
