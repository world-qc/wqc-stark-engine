//! C2b: Born-rule constraints linking terminal statevector amplitudes to outcome probabilities.

use std::collections::BTreeMap;

use p3_field::PrimeCharacteristicRing;
use p3_mersenne_31::Mersenne31;

use crate::distribution::DistributionSegment;

/// Maximum qubit width for in-segment terminal statevector (C2b v1).
pub const BORN_AIR_MAX_QUBITS: usize = 16;

/// Fixed-point scale shared with quantum execution AIR.
pub const BORN_FIXED_POINT_SCALE: f64 = 10_000.0;

/// Allowed absolute error when comparing Born probabilities (f64).
pub const BORN_PROB_EPSILON: f64 = 1e-5;

/// Grid the prover snaps each terminal amplitude component onto before it is
/// bound (`round(x * 1e6) / 1e6`, zk-STARK.md §7.1).
pub const BORN_AMPLITUDE_GRID: f64 = 1e-6;

/// How far the probability mass of a grid-snapped statevector may sit from 1.0.
///
/// Snapping moves a component `x` by at most `h = BORN_AMPLITUDE_GRID / 2`, so
/// `x²` moves by at most `2|x|h + h²`. Summed over every component this is the
/// most the snapped vector's mass can differ from that of a normalized state;
/// [`BORN_PROB_EPSILON`] covers floating-point error on top. A non-finite
/// component gives a non-finite tolerance, which the caller rejects.
pub fn born_mass_tolerance(statevector: &[(f64, f64)]) -> f64 {
    let h = BORN_AMPLITUDE_GRID / 2.0;
    statevector.iter().fold(BORN_PROB_EPSILON, |t, (re, im)| {
        t + 2.0 * h * (re.abs() + im.abs()) + 2.0 * h * h
    })
}

/// One terminal MEASURE wire in program order.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BornMeasureSpec {
    pub qubit: u32,
    pub cbit: u32,
}

/// Qiskit-order bitstring from classical register contents (`cbit 0` = rightmost).
pub fn outcome_key_from_classical(classical: &[u8]) -> String {
    let n = classical.len();
    let mut bits = vec![b'0'; n];
    for (cbit, &val) in classical.iter().enumerate() {
        let pos = n - 1 - cbit;
        bits[pos] = if val == 1 { b'1' } else { b'0' };
    }
    unsafe { String::from_utf8_unchecked(bits) }
}

fn outcome_key(
    basis_index: usize,
    measures: &[BornMeasureSpec],
    classical_bit_count: usize,
) -> String {
    let mut bits = vec![0u8; classical_bit_count];
    for spec in measures {
        let bit = (basis_index >> spec.qubit) & 1;
        bits[spec.cbit as usize] = bit as u8;
    }
    outcome_key_from_classical(&bits)
}

/// Born probabilities for terminal Z measurements from a dense terminal statevector.
pub fn born_probabilities_from_statevector(
    statevector: &[(f64, f64)],
    qubit_count: usize,
    measures: &[BornMeasureSpec],
    classical_bit_count: usize,
) -> Option<BTreeMap<String, f64>> {
    if qubit_count > BORN_AIR_MAX_QUBITS {
        return None;
    }
    let dim = 1usize << qubit_count;
    if statevector.len() != dim {
        return None;
    }
    if classical_bit_count == 0 || measures.is_empty() {
        return None;
    }

    let mut probs: BTreeMap<String, f64> = BTreeMap::new();
    for (basis, (re, im)) in statevector.iter().enumerate() {
        let p = re * re + im * im;
        if p == 0.0 {
            continue;
        }
        let key = outcome_key(basis, measures, classical_bit_count);
        *probs.entry(key).or_insert(0.0) += p;
    }
    Some(probs)
}

fn probabilities_close(claimed: f64, actual: f64) -> bool {
    claimed.is_finite() && actual.is_finite() && (claimed - actual).abs() <= BORN_PROB_EPSILON
}

fn probabilities_match(claimed: &[(String, f64)], recomputed: &BTreeMap<String, f64>) -> bool {
    if claimed.len() != recomputed.len() {
        return false;
    }
    for (key, claimed_p) in claimed {
        let Some(actual) = recomputed.get(key) else {
            return false;
        };
        if !probabilities_close(*claimed_p, *actual) {
            return false;
        }
    }
    true
}

/// Reason the Born binding fails, without printing. `None` when the binding holds.
pub fn born_constraint_failure(segment: &DistributionSegment) -> Option<(u32, String)> {
    let Some(binding) = &segment.born_binding else {
        return None;
    };

    if binding.qubit_count as usize > BORN_AIR_MAX_QUBITS {
        return Some((1, "qubit_count exceeds C2b limit".to_string()));
    }

    let measures: Vec<BornMeasureSpec> = binding
        .measures
        .iter()
        .map(|(q, c)| BornMeasureSpec {
            qubit: *q,
            cbit: *c,
        })
        .collect();

    let recomputed = match born_probabilities_from_statevector(
        &binding.terminal_statevector,
        binding.qubit_count as usize,
        &measures,
        binding.classical_bit_count as usize,
    ) {
        Some(probs) => probs,
        None => return Some((2, "invalid terminal statevector shape".to_string())),
    };

    if !probabilities_match(&segment.probabilities, &recomputed) {
        return Some((
            3,
            "claimed probabilities do not match statevector Born rule".to_string(),
        ));
    }

    let total: f64 = recomputed.values().sum();
    // `total > 0` used to skip this check. A zero or non-finite state then
    // matched an empty table and was accepted. The amplitudes sit on the
    // snapping grid, so the mass is 1.0 only to within what snapping can move.
    let tolerance = born_mass_tolerance(&binding.terminal_statevector);
    if !total.is_finite() || !tolerance.is_finite() || (total - 1.0).abs() > tolerance {
        return Some((
            4,
            format!("probability mass deviates from 1.0 (sum={total})"),
        ));
    }

    None
}

/// Returns `0` when Born binding data is present and consistent; nonzero error code otherwise.
pub fn evaluate_born_constraint_sum(segment: &DistributionSegment) -> u32 {
    match born_constraint_failure(segment) {
        None => 0,
        Some((code, message)) => {
            eprintln!("[STARK Core][Born] {message}");
            code
        }
    }
}

/// Mersenne31-style accumulator for Born constraints (`ZERO` iff satisfied or not applicable).
pub fn born_constraint_accumulator(segment: &DistributionSegment) -> Mersenne31 {
    if evaluate_born_constraint_sum(segment) == 0 {
        Mersenne31::ZERO
    } else {
        Mersenne31::ONE
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::distribution::{calculate_probability_digest, BornBinding};

    #[test]
    fn bell_state_born_probs_match_segment() {
        let inv_sqrt2 = 1.0f64 / 2.0f64.sqrt();
        let sv = vec![(inv_sqrt2, 0.0), (0.0, 0.0), (0.0, 0.0), (inv_sqrt2, 0.0)];
        let measures = vec![
            BornMeasureSpec { qubit: 0, cbit: 0 },
            BornMeasureSpec { qubit: 1, cbit: 1 },
        ];
        let probs = born_probabilities_from_statevector(&sv, 2, &measures, 2).expect("born");
        let p00 = probs.get("00").copied().unwrap_or(0.0);
        let p11 = probs.get("11").copied().unwrap_or(0.0);
        assert!((p00 - 0.5).abs() < 1e-9);
        assert!((p11 - 0.5).abs() < 1e-9);

        let prob_vec: Vec<(String, f64)> = probs.into_iter().collect();
        let binding = BornBinding::from_specs(2, 2, &[(0, 0), (1, 1)], sv).expect("bind");
        let segment = DistributionSegment {
            sample_seed: 1,
            shots: 128,
            measurement_spec_hash: "spec".into(),
            probability_digest: calculate_probability_digest(&prob_vec),
            probabilities: prob_vec,
            born_binding: Some(binding),
        };
        assert_eq!(evaluate_born_constraint_sum(&segment), 0);
    }

    #[test]
    fn tampered_born_probs_rejected() {
        let inv_sqrt2 = 1.0f64 / 2.0f64.sqrt();
        let sv = vec![(inv_sqrt2, 0.0), (0.0, 0.0), (0.0, 0.0), (inv_sqrt2, 0.0)];
        let binding = BornBinding::from_specs(2, 2, &[(0, 0), (1, 1)], sv).expect("bind");
        let segment = DistributionSegment {
            sample_seed: 1,
            shots: 128,
            measurement_spec_hash: "spec".into(),
            probability_digest: calculate_probability_digest(&[("0".into(), 1.0)]),
            probabilities: vec![("0".into(), 1.0)],
            born_binding: Some(binding),
        };
        assert_ne!(evaluate_born_constraint_sum(&segment), 0);
    }

    #[test]
    fn single_qubit_h_state_born_roundtrip() {
        let inv_sqrt2 = 1.0f64 / 2.0f64.sqrt();
        let sv = vec![(inv_sqrt2, 0.0), (inv_sqrt2, 0.0)];
        let measures = vec![BornMeasureSpec { qubit: 0, cbit: 0 }];
        let probs = born_probabilities_from_statevector(&sv, 1, &measures, 1).expect("born");
        assert!((probs.get("0").copied().unwrap_or(0.0) - 0.5).abs() < 1e-9);
        assert!((probs.get("1").copied().unwrap_or(0.0) - 0.5).abs() < 1e-9);
    }

    fn computational_zero(claimed: Vec<(String, f64)>) -> DistributionSegment {
        let binding =
            BornBinding::from_specs(1, 1, &[(0, 0)], vec![(1.0, 0.0), (0.0, 0.0)]).expect("bind");
        DistributionSegment {
            sample_seed: 1,
            shots: 1,
            measurement_spec_hash: "spec".into(),
            probability_digest: "ignored".into(),
            probabilities: claimed,
            born_binding: Some(binding),
        }
    }

    #[test]
    fn born_match_accepts_error_inside_epsilon_and_rejects_outside() {
        let inside = computational_zero(vec![("0".into(), 1.0 + 5e-6)]);
        assert_eq!(born_constraint_failure(&inside), None);

        let outside = computational_zero(vec![("0".into(), 1.0 + 2e-5)]);
        let (code, message) = born_constraint_failure(&outside).expect("reject");
        assert_eq!(code, 3);
        assert!(message.contains("Born rule"));
    }

    /// A uniform state on `n` qubits with every amplitude snapped onto the grid,
    /// optionally scaled, with the claimed table recomputed from it.
    fn snapped_uniform(n: u32, scale: f64) -> DistributionSegment {
        let dim = 1usize << n;
        let amp = scale / (dim as f64).sqrt();
        let amp = (amp / BORN_AMPLITUDE_GRID).round() * BORN_AMPLITUDE_GRID;
        let sv = vec![(amp, 0.0); dim];
        let measures: Vec<BornMeasureSpec> = (0..n)
            .map(|q| BornMeasureSpec { qubit: q, cbit: q })
            .collect();
        let probs: Vec<(String, f64)> =
            born_probabilities_from_statevector(&sv, n as usize, &measures, n as usize)
                .expect("born")
                .into_iter()
                .collect();
        let specs: Vec<(u32, u32)> = (0..n).map(|q| (q, q)).collect();
        let binding = BornBinding::from_specs(n, n, &specs, sv).expect("bind");
        DistributionSegment {
            sample_seed: 1,
            shots: 1,
            measurement_spec_hash: "spec".into(),
            probability_digest: calculate_probability_digest(&probs),
            probabilities: probs,
            born_binding: Some(binding),
        }
    }

    /// From 13 qubits a uniform state snapped onto the grid has mass more than
    /// `BORN_PROB_EPSILON` from 1.0 (1.28e-4 at 14 and 16). That is snapping, not
    /// a wrong state, so it must pass; a mass off by more than snapping allows
    /// must not.
    #[test]
    fn born_mass_allows_grid_snapping_only() {
        for n in [13, 14, 15, 16] {
            assert_eq!(
                born_constraint_failure(&snapped_uniform(n, 1.0)),
                None,
                "{n} qubits"
            );
        }
        for n in [8, 14, 16] {
            let failure = born_constraint_failure(&snapped_uniform(n, 1.001));
            assert_eq!(failure.map(|f| f.0), Some(4), "{n} qubits scaled");
        }
    }

    #[test]
    fn born_mass_tolerance_adds_each_component_snapping_bound() {
        let h = BORN_AMPLITUDE_GRID / 2.0;
        let expected = BORN_PROB_EPSILON + 2.0 * h * (0.5 + 0.25) + 2.0 * h * h;
        let got = born_mass_tolerance(&[(0.5, -0.25)]);
        assert!((got - expected).abs() < 1e-18, "{got} != {expected}");
        assert_eq!(born_mass_tolerance(&[]), BORN_PROB_EPSILON);
    }

    #[test]
    fn born_mass_tolerance_is_not_finite_for_a_non_finite_amplitude() {
        assert!(!born_mass_tolerance(&[(f64::NAN, 0.0)]).is_finite());
        assert!(!born_mass_tolerance(&[(0.5, f64::INFINITY)]).is_finite());
    }

    #[test]
    fn born_match_rejects_non_finite_and_zero_mass() {
        let nan = computational_zero(vec![("0".into(), f64::NAN)]);
        assert_eq!(born_constraint_failure(&nan).map(|e| e.0), Some(3));

        let binding =
            BornBinding::from_specs(1, 1, &[(0, 0)], vec![(0.0, 0.0), (0.0, 0.0)]).expect("bind");
        let zero = DistributionSegment {
            sample_seed: 1,
            shots: 1,
            measurement_spec_hash: "spec".into(),
            probability_digest: calculate_probability_digest(&[]),
            probabilities: vec![],
            born_binding: Some(binding),
        };
        let (code, message) = born_constraint_failure(&zero).expect("reject zero mass");
        assert_eq!(code, 4);
        assert!(message.contains("mass"));
    }

    #[test]
    fn born_match_rejects_extra_key_even_when_its_mass_is_tiny() {
        let extra = computational_zero(vec![("0".into(), 1.0), ("1".into(), 1e-6)]);
        assert_eq!(born_constraint_failure(&extra).map(|e| e.0), Some(3));
    }
}
