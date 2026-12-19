# wqc-sv-stark

State-vector STARK leaf (v2). A leaf proves that applying a circuit to |0…0⟩ yields a final
state vector with a given terminal digest, and leaves recurse and aggregate into a root of
roughly constant size.

Status: proves terminal `sample_counts` tasks on the network (capability bit 5); mid-circuit
circuits ship behind bit 6 (see [Mid-circuit measurement](#mid-circuit-measurement)).

## What a proof means

- **Circuit.** The gate list and qubit count are committed as preprocessed columns when the
  leaf is built. A proof only verifies against the verifier of the circuit it was built for
  (`Leaf::verifier()`), so a verifier must be derived from the expected circuit, never taken
  from the prover.
- **Statement.** `[context(4), digest(4)]`, eight Goldilocks elements and fixed (a sampling
  leaf appends the seed, shot count and counts digest; see [Sampling](#sampling)). The context
  binds the proof to its dispatch (below); the digest is computed in-circuit from the final
  state. Both are public values of the proof, so a proof verifies only against its own. The
  statement does not name the circuit: it is meaningful only together with that circuit's
  verifier.
- **Context.** `leaf::Dispatch { circuit_id, sub_task_id, node_id, slice_id }.context()`:
  SHA3-256 of `WQC_SV_CTX_V1` followed by each field as its byte length (`u32`
  little-endian, counting UTF-8 bytes, not characters) and its UTF-8 bytes, in that order;
  the 32 bytes split into four little-endian `u64` words, each reduced modulo the Goldilocks
  prime `2^64 − 2^32 + 1`. That keeps about 128 bits of collision resistance (the birthday
  bound on 256 bits; the reduction merges a 2^-32 fraction of each word's values). The tag's
  `V1` versions this encoding only, not the leaf format. Known-answer tests pin the encoding,
  including a reduced word and a non-ASCII field.
  - The fields are hashed exactly as the orchestrator signed them, with no normalization. Their
    canonical forms (hex case of `circuit_id`, the `node_id` notation, `slice_id` for an
    unsliced task) and their relation to v1's binding (`circuit_id`, `node_id`, `slice_id`,
    `output_hash`, NUL-separated) are for the v2 spec in wqc-docs to fix.
  - A verifier builds the expected statement from the dispatch it signed and the digest it
    expects, never from the prover's `LeafProof::statement`; `Leaf::verify_dispatch` does
    this.
  - The context differs per node, so a node cannot submit another node's proof, while the
    digest is the same for every honest node: a quorum compares `statement[4..]`, not whole
    statements.
  - Not included: the output payload (the digest is the result; the payload will be checked
    against it), the security tier (part of the verifier), and measurement data (a Born
    leaf's own statement).
- **Digest.** A Poseidon2 sponge (Goldilocks, width 8, rate 4) over the final amplitudes, two
  amplitudes per block, from the zero state; the digest is the first four state elements.
  The round constants are not the standard Goldilocks Poseidon2 ones: they are drawn from
  `SmallRng::seed_from_u64(7)` (rand pinned to `=0.10.3`) and fixed by a known-answer test.
- **Arithmetic.** Amplitudes are integers in units of 2^-28 (`S = 2^28`). Each gate output
  is `Σ m·a / S` rounded to nearest, ties up: the gate table proves `b·S + r = Σ m·a + S/2`
  with `r ∈ [0, S)` and `b ∈ [−2S, 2S)` range-checked. Both sides stay below 2^60 in
  magnitude, so the field equation is the integer one.
- **What the result is.** The final integer state vector of the fused circuit (see
  [Fusion](#fusion)) is the result: execution is integer-only and bit-exact on any hardware
  (CPU or GPU), and a float view is that vector divided by `S`. Gate matrices are rounded from
  `f64` once, at build, after fusion; the one platform-dependent step there would be the
  `sin`/`cos` of RX/RY/RZ, so they come from the pure-Rust `libm` (pinned to `=0.2.16`) and
  every party derives the same circuit. Known-answer tests pin a few quantized rotations and a
  fused product; the pins are what guarantee the rest.
- **Error.** Per gate (fused gates count once), the L2 distance from the ideal state grows by at most
  `(√(2^(n+1)) + 2√8) · 2^-29` (output rounding, plus matrix quantization). For n = 16 and
  1000 gates that bound is 6.8e-4; random circuits measure about 7e-6, since nearest rounding
  is unbiased and the error walks rather than drifts.

## Limits

- `1 ≤ n ≤ 20` qubits (`MAX_QUBITS`). The boundary, digest and sampling tables have `2^n` rows,
  so above n = 16 the states, not only the gate rows, set a prover's memory: about 4.7 KB per
  gate row plus 6.0 KB per basis state (11.5 KB with sampling). Measured (live heap, normal,
  8-core Mac): n = 20 proves one rounding step (2^19 rows) in 51 s and 8.7 GiB, and 2^22 rows
  in 203 s and 24.3 GiB (283 s and 29.7 GiB with 1024 shots), against 18.8 GiB at n = 16 and
  2^22 rows; the proof stays about 300 KB and verifies in 10–32 ms. A node therefore budgets
  a unitary leaf as `leaf::effective_rows(n, rows)`, the rows plus 3 per basis state above
  2^16, against what it can prove; up to n = 16 that is the rows.
- A sampling leaf's Born tables cost memory at every n: on Linux (peak RSS, alike at every
  security level) 4.9–6.0 KB per basis state, and up to 6.4 KB per row of the draw table,
  which is `born::draw_rows(shots)` (about 2 per shot) padded to a power of two. At n = 16
  and 2^17 rows a leaf takes 0.97 GiB unitary, 1.31 GiB with 64 shots and 2.64 GiB with 2^16
  shots. A node budgets a leaf as `leaf::sampling_effective_rows(n, rows, shots)`:
  `effective_rows` plus, with shots, 1.5 rows per basis state and per padded draw row.
- At most `2^22` gate rows (`MAX_ROWS`): rounding steps × `2^(n−1)`, so 128 rounding steps at
  n = 16. `leaf::gate_rows(n, gates)` counts them without building the leaf (it is the work
  `W` a scheduler compares with what a node can prove); `build` rejects a circuit over the
  limit. Proving takes about 4.6 KB per gate row plus 0.3 GB, so a leaf at the limit needs
  about 20 GB. Building its verifier alone (`leaf::build_verifier`, see below) peaks at about
  370 bytes per gate row (1.45 GB at the limit) and keeps under 1 MB;
  `leaf::verifier_peak_bytes(n, rows, shots)` is an upper estimate of that peak, for a
  scheduler to size what it verifies to its memory.
- Gates: wqc-core's unitary gate set — H, X, Y, Z, S, T, CNOT, CZ, CCNOT, RX, RY, RZ — with the same
  matrices and phases as its dense engine (a test checks each gate against those formulas,
  global phase included, since it changes the digest). Rotation angles become fixed-point
  matrices. There is no public arbitrary-matrix gate; the protocol has none (the
  `CUSTOM_UNITARY` capability bit names the rotations).
- `build` rejects targets or controls outside `n`, repeated controls, and matrices that are
  not unitary up to rounding (which includes a NaN or infinite angle).
- The gate tables have `2^(n−1)` rows per rounding step. The rounding steps are split over up
  to three gate tables (the two largest powers of two that fit, then the rest; an empty one is
  omitted), so the rows pad to at most about a quarter more than needed instead of nearly
  double. A fused gate
  rounds unless its quantized matrix is monomial: in practice H, T and RX/RY/RZ at generic
  angles round, while X, Y, Z, S, CNOT, CZ, CCNOT (and rotations such as RZ(π)) add no rows
  (see below). On an 8-core machine, a leaf at n = 16 with 64 rounding steps takes about 33 s
  and 11 GB to prove; a 64-gate brickwork of RY and CNOT layers (32 steps) takes 19 s and 5.5
  GB, and 64 gates cycling H / CNOT / RY / T (20 steps after fusion, 16 + 4) take 13 s and
  3.5 GB.

## Monomial gates

X, Y, Z, S, CNOT, CZ and CCNOT (and any rotation whose quantized matrix is monomial) map each
amplitude to one other times a unit phase, and their fixed-point outputs are exact. `build` folds them into a frame instead of giving them rows:
logical amplitude `k` is `i^phase[k]` times stored position `perm[k]`. A rounding step reads
the stored positions its logical pairs map to, with the phases folded into its matrix entries
(exact), and the boundary table applies the final frame before the digest. The result is the
dense execution's bit for bit (a test checks random circuits); only the rows change.

A circuit whose gates are all monomial after fusion has no rounding step and so no leaf: from
`|0…0⟩` it reaches one basis state times `i^phase`, with no superposition. `leaf::monomial_state`
returns that state (the frame's position of the stored `|0…0⟩`), the same as the dense execution
(a test checks it), and a verifier recomputes such a circuit's results from it instead of
verifying a proof (`wqc_sv_monomial_outputs` in `wqc-stark-ffi` gives the register every shot reads, the `|0…0⟩` amplitude and the observables' values).

## Fusion

`build` first rewrites the gate list by one fixed rule, and the result is defined on the
rewritten list. Each qubit keeps a pending product of the single-qubit gates applied to it
(rounding or monomial) since a multi-qubit gate last touched it. A gate with controls first
emits the pending products of the qubits it touches, as control or target, in ascending qubit
order, then itself; at the end the remaining products are emitted in ascending qubit order.
A product is computed in `f64` from the gates' unrounded matrices, each new gate multiplied
from the left: the run `G_1, …, G_L` (in circuit order) becomes `G_L · … · G_1`. Each step
`a · b` (`a` the new gate, `b` the product so far) is computed entry by entry as
`(a_r0·b_0c) + (a_r1·b_1c)` with complex products `(xr·yr − xi·yi, xr·yi + xi·yr)` (IEEE
basic operations, no fused multiply-add), and the final product is rounded once like any gate
matrix. `build` validates the fused gates as it does the given ones.

So a run of single-qubit gates costs at most one rounding step, and none if its product
rounds to a monomial matrix (H·H, H·Z·H, RZ(π/2)²). A lone gate is unchanged, but a
single-qubit gate is emitted where its run ends, not where it appears, so rounding steps on
different qubits may run in another order than written. A gate never moves past another gate
that touches its qubit: an RZ on a CNOT's control qubit stays on its side of the CNOT,
although the two commute. Changing the rule changes the result, so the rule is part of the
leaf format: before anything consumes these digests, the leaf format will be tied to a
capability bit or leaf version, and a new rule needs a new one.

## Sampling

`leaf::build_sampling(level, n, gates, sampling)` builds a `sample_counts` leaf: the same
circuit followed by terminal Z measurements (`Sampling { measures, cbits, shots }`, each
`Measure { qubit, cbit }`), and a proof also proves the counts of `shots` shots drawn from the
final state under a seed. The unitary part and its digest are unchanged; the sampling tables
read the final amplitudes from the boundary table, so one proof covers both.

- **Weights.** `p_b = re_b² + im_b²` of the final logical amplitudes (integers in units of
  2^-56), with running sums `C_b = p_0 + … + p_b` and total `T = C_{2^n−1}` (about 2^56; it
  is not exactly 2^56 because of rounding, and nothing is divided by it).
- **Draws.** Draw `j` is `u_j = r_j mod 2^57`, where `r_j` is word `j mod 4` of the leaf's
  Poseidon2 permutation of `[seed_lo, seed_hi, ⌊j/4⌋, 0, 0x50524631, 0, 0, 0]`, as a
  canonical integer below the Goldilocks prime `p`. The words below `2^57 − 2^32 + 1` occur
  equally often among field elements, and all of `[0, T)` lies below that, so an accepted draw
  is uniform on `[0, T)`.
- **Choice.** A draw with `u_j ≥ T` is rejected; otherwise it picks the basis state `b` with
  `C_{b−1} ≤ u_j < C_b`. Draws continue until `shots` are accepted, so each shot picks `b`
  with probability `p_b / T`. About half the draws are accepted; the leaf provides
  `2s + 14⌈√(2s)⌉ + 128` draws (rounded up to a multiple of four) for `s` shots, which run out
  with probability below 2^-115, and proving fails if they do.
- **Counts.** A shot of basis state `b` counts toward the classical register its measurements
  give it: bit `cbit` is the measured qubit's bit, a later measure into the same cbit wins,
  and unmeasured cbits are 0. The counts are a vector indexed by the register value
  (`max(2^cbits, 4)` entries), and their digest is a Poseidon2 sponge over that vector, four
  counts per block from the zero state, the first four state elements (`born::counts_digest`).
- **Statement.** `[context(4), digest(4), seed_lo, seed_hi, shots, counts_digest(4)]`
  (`SAMPLING_STATEMENT_LEN = 15`). The measurements and shot count are part of the circuit;
  the seed is not, so one verifier serves every seed. `Leaf::verify_sampling(proof, &dispatch,
  digest, seed, &counts)` builds the expected statement from the dispatch, the expected state
  digest, the dispatched seed and the reported counts. The statement holds only the counts'
  digest, which reduces each count mod p, so the reported counts must be canonical: a `u64`
  vector of `counts_len` entries, each at most `shots`, summing to `shots`.
  `verify_sampling` checks this; a caller building the statement with `sampling_statement`
  must check it too. Every honest node reports the same counts, so a quorum compares
  `statement[4..]` once each node's counts pass that check.
- **Not v1's sampling.** v1 draws `f64` values from `StdRng` (ChaCha12) against `f64`
  probabilities, which cannot be proved at reasonable cost. The same seed gives different
  counts here, from the same distribution.
- **Limits.** `1 ≤ shots ≤ 2^16`, `1 ≤ cbits ≤ 16`, every measure inside `n` and `cbits`.
- **Cost.** The sampling adds `2^n` weight rows, the draw rows, a quarter as many
  permutations, and `max(2^cbits, 4)/4` counts rows. On an 8-core machine, a leaf at n = 16
  with 64 rounding steps, all 16 qubits measured, proves in 35 s with 1024 shots and 42 s with
  2^16 shots (35 s without sampling); the proof grows by about 80–100 KB.

## Segments

A circuit too deep for one leaf ([`MAX_ROWS`]) is cut into segments; the protocol proves only
the last one (the tail), from the state the head reaches, which every verifier computes. A segment
leaf (`leaf::build_segment`) proves its gates from the state the earlier segments reach instead
of `|0…0⟩`: that state is a preprocessed column (the initial value of each stored position,
real and imaginary, in a separate boundary table `wqc/boundary_seg`), so it is part of the
circuit. A verifier computes it with `leaf::segment_start` (each earlier segment fused on its
own, applied in order, in the leaf's fixed-point arithmetic) and builds the segment's verifier
from it (`leaf::build_segment_verifier`), as it builds the gates; a proof made from another state
fails. The statement is a leaf's (`[context, digest]`, or a sampling one when the last segment
samples), and a leaf from `|0…0⟩` keeps its own boundary table, so its format is unchanged.

- **Result.** Each segment is fused on its own, so a cut circuit rounds differently from the
  whole one fused at once: the result is that of the segments applied in order, and the cut is
  part of what is proved.
- **Cost.** Measured at n = 16 and 2^21 gate rows (low, 8-core Mac): a segment leaf builds in
  7.6 s, proves in 39–40 s and its proof is 211 KB, against 7.5 s, 38–41 s and 206–211 KB for
  a leaf from `|0…0⟩`; peak memory varied from 6.4 to 9.4 GiB across runs of either.
- **Roots.** A root over segment leaves wraps like any other (see the wrap's measurements).
- **Cutting.** `segment::Segments` holds a terminal circuit cut at gate positions (indices
  into its unitary gates as `wire::parse_circuit` reads them): each segment's start, leaf,
  low-memory verifier and gate rows; only the last segment samples. The circuit travels whole
  with the cuts and the segment's index, so every party derives the same segments.
  `segment::plan_tail` finds the earliest cut whose tail fits a row limit. Only that tail is
  proved: its start is computed by every verifier, so a proof of the head would show nothing
  more. The head's depth is bounded by that computation, not by a leaf. `segment_start` keeps
  only the `2^n` amplitudes, not the head's rows, so its memory does not grow with the head: a
  head of 1.6·10^9 gate rows (n = 16, about 50,000 rotations) takes 14 s on an 8-core Mac. At
  n = 8 with a 4.2·10^6-row head, a tail verifier peaks at 83 MB, against 1.66 GB when the head's
  rows were kept.
- **Verifying a cut task.** The leaves JSON (`root_input`) takes `cuts` and `segment` per leaf.
  It builds one leaf at a time and keeps only its verifier (`root::verified_root_over`), so the
  peak is one prepared leaf, not all of them. Verifying a tail costs computing the head's
  state, about 3.4 µs per gate row of the tail (its leaf is built again), 1.6 s for the root
  and 8 s for the wrap (n = 16, normal, 8-core Mac).

## Mid-circuit measurement

`wire::parse_leaf(json, n)` reads a circuit with mid-circuit semantics (a RESET, an IF, or a
unitary gate after a MEASURE) as a unitary circuit with terminal measurements, by deferring the
measurements. The rewritten circuit is what the leaf proves, so the rule is part of the leaf
format (capability bit 6 in the protocol); a circuit without mid-circuit semantics is read
exactly as `parse_circuit` reads it.

- `MEASURE q → c` emits nothing; `c` is now held by `q`.
- `IF(c == v) U` emits `U` with the qubit holding `c` added to its controls, between two X on
  that qubit when `v == 0`. A cbit never measured is 0: `U` is emitted unchanged when `v == 0`
  and dropped when `v == 1`. `U` is a one-qubit gate, CNOT or CZ (an IF of CCNOT, MEASURE,
  RESET or IF is rejected), so a controlled `U` has at most two controls.
- `RESET q` emits nothing when `q` is fresh (untouched by any gate, MEASURE or IF since the
  start or its last RESET). Otherwise it adds an ancilla `a` (numbered from `n`) and emits
  `CNOT(q, a)`, `CNOT(a, q)`: `q` is back in `|0⟩` and every cbit `q` held is now held by `a`.
  No gate targets `a` again; it can only be the control an IF on one of those cbits adds.
  "Touched" is conservative: a qubit used only as a control still counts, so its RESET takes
  an ancilla even if it is still `|0⟩`.
- Each measured cbit is measured at the end from the qubit holding it, in cbit order.

It rejects a gate (or an IF's gate) on a measured qubit before its RESET, as wqc-core does.
That rule is what makes deferring exact: a measured qubit stays frozen in the Z basis, so
measuring it at the end, or using it as a quantum control, gives the distribution measuring it
at once and controlling classically gives; an ancilla left unmeasured is traced out, which is
what RESET does to the old value. A test follows every measurement branch of random dynamic
circuits in `f64` and compares the register distribution with the rewritten circuit's within
1e-9. Each ancilla doubles the gate rows; the limits on qubits (ancillas included) and rows
apply as for any leaf. Counts differ from wqc-core's shot-by-shot sampler for the same seed,
from the same distribution.

## Scalar and expectation outputs

A unitary leaf (`leaf::build`) proves the final state's digest, not the value a
`statevector_scalar` or `expectation` task reports. `outputs` closes that gap without changing
the leaf: the node publishes the final integer state with its proof, and a verifier checks
that it hashes to the proved digest (`check_state`) and computes the values from it. Every
party calls the same functions, so a value is bit-identical wherever it is computed.

- **State bytes.** The `2^n` logical amplitudes in index order, each `re` then `im` as `i64`
  little-endian in units of `2^-28`: 16 bytes per amplitude, 1 MiB at n = 16
  (`encode_state`, `decode_state`).
- **Scalar.** The amplitude of `|0…0⟩`, divided by `S` (`amplitude_zero`).
- **Expectation.** For a Pauli string `P` in Qiskit order (rightmost character on qubit 0),
  with `P|i⟩ = phase_i |P(i)⟩`: the real part of `Σ_i conj(ψ_{P(i)}) · phase_i · ψ_i`, summed
  exactly in `i128` and scaled once by `S²` (`pauli_expectation`; the sum is real up to
  nothing, since the terms for `i` and `P(i)` are conjugates). An observable
  `Σ coeff_k · P_k` accumulates its terms in order in `f64` (`observable`).
- **Grid.** Values are rounded onto wqc-core's published `1e-6` grid, half away from zero, as
  every `ComplexResult` is before it is hashed or compared (`snap`).

FFI: `wqc_sv_state_outputs(n, state, digest, observables)` does the check and returns the
scalar and each observable's value in one call, so the state is hashed once.

## Security levels

The orchestrator's `security_level` sets the leaf's FRI query count: `leaf::build` takes a
`SecurityLevel` and uses `FriParams::leaf`. Every tier uses rate 1/4 and a 16-bit query PoW;
prove time and memory are set by the rate, so they are nearly the same at every tier
(n = 16 with 64 rounding steps, the worst case for 64 gates: 32–35 s), and the tier mainly
changes the leaf proof size.

Every recursion proof (layers and aggregation) uses `FriParams::RECURSION`; the public
constructors take no FRI parameters. A tree is therefore as sound as its leaves' tier, and the
recursion's own FRI parameters are the same at every tier. A layer's verifier still depends on
its child, so the first layer over a `low` leaf and over an `ultra` leaf are different
verifiers. Recursion proofs are roughly the same size at every tier.

| | FRI queries | `log_blowup · q + PoW` | Estimated bits | Binding term | Proof size (n = 16, 64 rounding steps, one gate table) |
|---|---:|---:|---:|---|---:|
| `low` leaf | 22 | 60 | 59 | FRI queries | 209 KB |
| `normal` leaf | 32 | 80 | 79 | FRI queries | 289 KB |
| `high` leaf | 37 | 90 | 89 | FRI queries | 332 KB |
| `ultra` (or empty) leaf | 42 | 100 | 95 | Field terms | 365 KB |
| Recursion layer / aggregation | 28 at rate 1/8 | 100 | 99 | FRI queries | 174–203 KB (first layer, low and ultra leaves, n = 4 and 16) |

Proof sizes vary by a few KB from proof to proof (postcard writes field elements as varints,
and their values follow the transcript; one 12-qubit circuit measured 320–328 KB across six
contexts), and each extra gate table adds about 20 KB, so a split leaf can be larger than a
one-table leaf with more rounding steps (48 steps, 32 + 16: 389 KB).

**Estimated bits** are conjectured soundness from p3-security 0.9.0-rc.2 (random-words regime,
128-bit collision-resistant commitments), for the largest leaves `MAX_ROWS` allows (n = 16,
128 rounding steps in one 2^22-row gate table). Fewer rounding steps only shorten the trace and
raise the field terms. The query phase comes out about a bit below the simple
`log_blowup · q + PoW` because of the rate's proximity margin. At `ultra` the binding terms are
the Goldilocks² ones that grow with the trace and the column count: the random combination
batching the opened columns (95.4 bits at 2^22 rows, 94.4 if the columns are counted
generously; 96.4 at 64 steps in 2^21 rows) and the LogUp fingerprint (97.0 at 2^22 rows, 98.0
at 2^21; 28 lookups per gate row, widest message 16). The built-in config grinds none of those
challenges, so more queries would not raise the ceiling; a larger extension field would.
The column and constraint counts behind the estimate are approximate (±1 bit). Proven
(Johnson-bound) soundness is far lower (38–58 bits), as for FRI-based STARKs generally; the
tiers rest on the conjectured regime.

- **The tier is not in the statement.** It is part of the leaf's verifier, and a proof made at
  another tier fails it. Build the verifier from the authoritative tier (the dispatched
  `SubTask.security_level`), never from anything the prover claims.
- **Names** parse trimmed and case-insensitive, like v1; empty means `ultra`. Unlike v1, an
  unknown name is rejected rather than treated as `ultra`.
- **Not v1's ladder.** v1 leaves use 8 / 16 / 32 / 40 queries on another field (wqc-docs
  `spec/zk-STARK.md` §5.1), and the fee multiplier `num_queries / 16` assumes that ladder.
  Both are to be updated when the orchestrator adopts v2 leaves.

## Usage

```rust,ignore
use wqc_sv_stark::digest::terminal_digest;
use wqc_sv_stark::exec::{execute, Gate};
use wqc_sv_stark::recursion::{verify, Aggregation, Layer};
use wqc_sv_stark::{leaf, SecurityLevel};

let level = SecurityLevel::parse("normal").expect("known tier");
let gates = vec![Gate::h(0), Gate::cnot(0, 1)];
let bell = leaf::build(level, 2, gates.clone())?;

// The node proves under its dispatch's context.
let d1 = leaf::Dispatch {
    circuit_id: "circuit-id",
    sub_task_id: "sub-task-1",
    node_id: "node-a",
    slice_id: "0",
};
let a = bell.prove(d1.context())?;

// The verifier never trusts `a.statement`: it expects a digest (the quorum's, or here one
// recomputed from honest execution) and its own dispatch.
let digest = terminal_digest(&execute(2, &gates).1);
bell.verify_dispatch(&a.proof, &d1, digest)?;
let expected_a = leaf::statement(d1.context(), digest)?;

// First recursion layer over leaves of this circuit; its proofs verify against the leaf
// statement with the layer's verifier.
let layer = Layer::over_leaf(&bell, &a)?;
let ra = layer.prove(&a.proof, &a.statement)?;
verify(&layer.verifier(), &ra.proof, &expected_a)?;

// 2-to-1 aggregation: the root verifies against left ‖ right.
let d2 = leaf::Dispatch { sub_task_id: "sub-task-2", ..d1 };
let b = bell.prove(d2.context())?;
let rb = layer.prove(&b.proof, &b.statement)?;
let agg = Aggregation::new((layer.verifier(), &ra), (layer.verifier(), &rb))?;
let root = agg.prove(&ra, &rb)?;
let expected_root = [expected_a, leaf::statement(d2.context(), digest)?].concat();
verify(&agg.verifier(), &root.proof, &expected_root)?;
```

A sampling leaf proves with a seed and also returns the counts:

```rust,ignore
let s = Sampling { measures: vec![Measure { qubit: 0, cbit: 0 }, Measure { qubit: 1, cbit: 1 }], cbits: 2, shots: 1024 };
let bell = leaf::build_sampling(level, 2, gates.clone(), s)?;
let (p, counts) = bell.prove_sampling(d1.context(), seed)?;
bell.verify_sampling(&p.proof, &d1, digest, seed, &counts)?;
```

Recursion goes through Plonky3-recursion's trusted prepared owners: each layer keeps its
child's verifier, so the child relation (tables, AIRs, preprocessed commitment) is fixed by
that verifier rather than read from the proof.

### Wire format and the verifier to keep

`wire::parse_circuit` reads wqc-core's gate JSON (`[{"type":"H","params":0},
{"type":"RZ","params":[0,0.5]}, …]`, terminal `MEASURE`s last; no RESET or IF), and
`wire::parse_counts` / `wire::counts_json` convert counts to and from the canonical
`{"counts":{"01":3,…},"shots":N}` (Qiskit key order, zero counts omitted; `parse_counts`
accepts only the exact bytes `counts_json` writes). They are meant for both sides: the verifier
(through the FFI) uses them now, and wqc-core is to use them when it proves v2 leaves, so both
derive the same gates and counts. `serde_json` parses with `float_roundtrip`, so an angle is
the exact `f64` the orchestrator marshaled; once wqc-core depends on this crate, feature
unification turns it on for its parsing too. Proofs travel
as `leaf::encode_proof` / `decode_proof` (postcard, pinned).

A `LeafVerifier` is a leaf's verifier and sampling without the proving data, to keep (one per
circuit). `Leaf::leaf_verifier()` takes it from a built leaf; `leaf::build_verifier(level, n,
gates, sampling)` builds it without one, in less memory: an internal `VerifyCfg` prepares
the same circuit with a PCS that computes the preprocessed commitment 64 runs of LDE rows at a
time (each run a coset of a smaller subgroup, under its own subtree) and keeps no prover data,
and delegates everything verification uses to the leaf config's PCS. A test checks the
commitment against the leaf config's, and verifiers built either way accept the same proofs.
At n = 16 the peak falls from about 0.94 KB to 0.37 KB per gate row (2^22 rows: 3.7 to 1.45
GB); what remains is the framework's own copies of the preprocessed columns. The orchestrator
reaches it through `wqc-stark-ffi` (`wqc_sv_leaf_rows`, `wqc_sv_max_rows`, `wqc_sv_leaf_qubits`, `wqc_sv_effective_rows`, `wqc_sv_sampling_effective_rows`, `wqc_sv_leaf_new` /
`wqc_sv_leaf_free`, `wqc_sv_verify_leaf`, `wqc_sv_verify_sampling_leaf`).

### A task's root

`root::prove_root` puts one layer over each leaf, then aggregates neighbours level by level,
carrying an odd last node up unchanged, so the root verifies against the leaf statements
concatenated in leaf order (`root::root_statement`). Nothing else is bound: the verifier
matches its manifest against those statements outside the proof. A `root::RootProof` carries
every recursion proof (`root::encode_root`, postcard), layers first, the root last; a single
leaf's root is its layer. `root::verify_root` rebuilds each layer and aggregation from the
leaves' circuits, checks each carried proof against the verifier its children give, and uses
it only to fix the next level's shape. The expected leaf statements come from the verifier
(`leaf::expected_sampling_statement` for a sampling leaf); `leaf::claimed_statement` reads a
proof's own, for the prover.

A layer needs its leaf's verifier with the leaf config, so both sides prepare each leaf with
its proving data: about 1 KB per gate row, plus about 180 MB for the layer and 350 MB more to
prove it (8-core Mac, 2^11 to 2^20 rows; layers take about 0.5 s to prepare and 1.6 s to prove
whatever the leaf). `VerifyCfg` cannot stand in yet: recursion needs the recursion traits of
the child config's PCS. The FFI has `wqc_sv_verify_root`, `wqc_sv_root_peak_bytes` and `wqc_sv_verify_wrap` (below).

### The SNARK wrap

A root's verifier depends on the task, and its statement's length on the leaves; the SNARK
(wqc-snark-wrap, Groth16 over BN254) is one fixed circuit. `wrap::prove_wrap` takes a verified
root (`root::verified_root`) through two stages and a top layer:

1. Each stage starts with a `wrap::DigestLayer`: it verifies its child with the child's relation
   read from the proof's shape and its preprocessed commitment as an input, and exports a
   4-element Poseidon2 digest of every table's public values (the child's statement among
   them) and that commitment (`wrap::statement_digest`). Two recursion layers follow
   (`wrap::NORMALIZE_LAYERS`); after them every proof has one shape (`wrap::FIXED_ROWS`,
   `wrap::FIXED_DEGREE_BITS`), whatever the leaves, tiers and tree.
2. The first stage binds the root's statement and relation. The second stage's digest layer
   sees only the fixed shape, so its circuit and every layer above it are the same for every
   task; its digest is the wrap digest.
3. A top layer at `FriParams::WRAP` (rate 1/64, 14 queries): fewer Merkle paths for the SNARK.
   Its preprocessed commitment (`wrap::top_commitment`) is one constant.

`wrap::verify_wrap` checks a `wrap::WrapProof` the way `root::verify_root` checks a root; the
top's statement is the task's wrap digest, the SNARK's only public input
(`wrap::snark_public_inputs`). `snark::snark_inputs` exports the top proof's verifier circuit
(`snark::SnarkCircuit`, the same for every task, the top commitment included as constants) and
its witness, and `snark::check` is the reference for every constraint the SNARK states.

A `wrap::WrapProof` travels as `wrap::encode_wrap` bytes (postcard; `wrap::decode_wrap` refuses
trailing bytes), and a root has at most `wrap::MAX_LEAVES` (64) leaves to be wrapped. The FFI's
`wqc_sv_verify_wrap` verifies a root and its wrap together, refuses more leaves before
verifying, and returns the wrap digest. It is `root_input::verify_wrap_json`, which runs the
same check on the published evidence JSON (leaves, root, wrap chain): a SettlementV4
challenger recomputes a settled task's wrap digest with it.

Measured (8-core Mac, every tier, 1 to 4 leaves, one top commitment throughout):
`prove_wrap` about 30 s, `verify_wrap` about 7.5 s, top proof 115 to 120 KB. The top verifier
circuit has 4,755 Poseidon2 rows, 20,583 ALU operations and 35,915 slots; with the top at
`FriParams::RECURSION` it would have 7,725, 37,315 and 62,497.

With 64 leaves (8-core Mac, 3-qubit leaves, `tests::the_wrap_takes_64_leaves`) every tier
reaches the same top commitment: the root takes about 436 s and 27.3 MB at normal, high and
ultra (about 298 s and 26.5 MB at low), and `prove_wrap` about 35 s. Roots over segment leaves
wrap to it too (`tests::segment_roots_wrap_to_the_same_top`).

## Tests

Run in release:

```sh
cargo test -p wqc-sv-stark --release
```

Debug builds assert AIR constraints inside `prove`, so the forgery tests are ignored there.
The crate is outside the workspace's `default-members` (Plonky3-recursion builds slowly) and
has its own CI job.
