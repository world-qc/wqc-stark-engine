//! Poseidon2 sponge over the final state; the digest is the leaf's terminal commitment.

use std::borrow::Borrow;

use crate::exec::*;
use crate::F;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_goldilocks::{
    GenericPoseidon2LinearLayersGoldilocks, GOLDILOCKS_POSEIDON2_HALF_FULL_ROUNDS,
    GOLDILOCKS_POSEIDON2_PARTIAL_ROUNDS_8,
};
use p3_matrix::dense::RowMajorMatrix;
use p3_poseidon2_air::{generate_trace_rows, Poseidon2Air, Poseidon2Cols, RoundConstants};

pub const DIGEST_LEN: usize = 4;

pub(crate) const PW: usize = 8;
pub(crate) const RATE: usize = 4;
pub(crate) const HALF: usize = GOLDILOCKS_POSEIDON2_HALF_FULL_ROUNDS;
pub(crate) const PARTIAL: usize = GOLDILOCKS_POSEIDON2_PARTIAL_ROUNDS_8;
pub(crate) const SBOX_DEG: u64 = 7;
pub(crate) const SBOX_REG: usize = 1;
pub(crate) type P2Air =
    Poseidon2Air<F, GenericPoseidon2LinearLayersGoldilocks, PW, SBOX_DEG, SBOX_REG, HALF, PARTIAL>;
pub(crate) type P2Cols<T> = Poseidon2Cols<T, PW, SBOX_DEG, SBOX_REG, HALF, PARTIAL>;

/// The leaf permutation's round constants, from the table (zk-STARK.md §6.4).
pub(crate) fn round_constants() -> RoundConstants<F, PW, HALF, PARTIAL> {
    use crate::poseidon2_constants::{LEAF_BEGINNING_FULL, LEAF_ENDING_FULL, LEAF_PARTIAL};
    let full = |rows: [[u64; PW]; HALF]| rows.map(|r| r.map(F::from_u64));
    RoundConstants::new(
        full(LEAF_BEGINNING_FULL),
        LEAF_PARTIAL.map(F::from_u64),
        full(LEAF_ENDING_FULL),
    )
}

pub(crate) fn perm_trace(inputs: Vec<[F; PW]>) -> RowMajorMatrix<F> {
    generate_trace_rows::<
        F,
        GenericPoseidon2LinearLayersGoldilocks,
        PW,
        SBOX_DEG,
        SBOX_REG,
        HALF,
        PARTIAL,
    >(inputs, &round_constants(), 0)
}

/// Sponge over the final state (2 amplitudes per block into the rate, from the zero state):
/// per-block (input, output) states and the digest.
pub fn sponge(fin: &[C]) -> (Vec<[F; PW]>, Vec<[F; PW]>, [F; DIGEST_LEN]) {
    let mut ins = Vec::new();
    let mut outs = Vec::new();
    let mut st = [F::ZERO; PW];
    for k in 0..fin.len() / 2 {
        let block = [
            fin[2 * k].0,
            fin[2 * k].1,
            fin[2 * k + 1].0,
            fin[2 * k + 1].1,
        ];
        for c in 0..RATE {
            st[c] += fi::<F>(block[c]);
        }
        let tr = perm_trace(vec![st]);
        let cols: &P2Cols<F> = tr.values.as_slice().borrow();
        let out = cols.ending_full_rounds[HALF - 1].post;
        ins.push(st);
        outs.push(out);
        st = out;
    }
    (ins, outs, [st[0], st[1], st[2], st[3]])
}

/// The digest a verifier recomputes from a published final state.
pub fn terminal_digest(fin: &[C]) -> [u64; DIGEST_LEN] {
    sponge(fin).2.map(|x| x.as_canonical_u64())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn permute(st: [F; PW]) -> [F; PW] {
        let tr = perm_trace(vec![st]);
        let cols: &P2Cols<F> = tr.values.as_slice().borrow();
        cols.ending_full_rounds[HALF - 1].post
    }

    /// The leaf permutation of `[0, 1, …, 7]`: a known answer that holds whatever
    /// `rand` the build has (zk-STARK.md §6.4).
    #[test]
    fn leaf_permutation_known_answer() {
        let out = permute(core::array::from_fn(|i| F::from_u64(i as u64)));
        assert_eq!(
            out.map(|v| v.as_canonical_u64()),
            [
                0xd8b2_1953_4ccb_b433,
                0xed6e_5080_0f15_ddde,
                0x98a7_1355_1b48_1188,
                0x4d73_4178_616e_4176,
                0xc45a_e1ca_8c3c_094d,
                0x0b55_4095_897f_8bf7,
                0xa4fb_11ec_084a_454f,
                0xd3c7_3d50_a93e_0787,
            ]
        );
    }

    /// Where the table came from: `SmallRng::seed_from_u64(7)` under rand 0.10.3. If a
    /// newer rand fails this, keep the table and drop this test; the known answer above
    /// is what pins the permutation. `SmallRng` is a different generator on 32-bit
    /// targets, so the table is the 64-bit draw and this test runs only there.
    #[test]
    #[cfg(target_pointer_width = "64")]
    fn leaf_table_is_rand_0_10_3_small_rng_7() {
        use crate::poseidon2_constants::{LEAF_BEGINNING_FULL, LEAF_ENDING_FULL, LEAF_PARTIAL};
        use rand::distr::StandardUniform;
        use rand::{RngExt, SeedableRng};
        // The table itself, drawn in `RoundConstants::from_rng`'s order.
        fn full(rng: &mut rand::rngs::SmallRng) -> [[u64; PW]; HALF] {
            core::array::from_fn(|_| {
                rng.sample::<[F; PW], _>(StandardUniform)
                    .map(|v| v.as_canonical_u64())
            })
        }
        let mut rng = rand::rngs::SmallRng::seed_from_u64(7);
        let beginning = full(&mut rng);
        let partial: [u64; PARTIAL] =
            core::array::from_fn(|_| rng.sample::<F, _>(StandardUniform).as_canonical_u64());
        let ending = full(&mut rng);
        assert_eq!(
            (beginning, partial, ending),
            (LEAF_BEGINNING_FULL, LEAF_PARTIAL, LEAF_ENDING_FULL)
        );
        // And the permutation built from it, against one built by `from_rng`.
        let drawn: RoundConstants<F, PW, HALF, PARTIAL> =
            RoundConstants::from_rng(&mut rand::rngs::SmallRng::seed_from_u64(7));
        for seed in 0..4u64 {
            let st: [F; PW] = core::array::from_fn(|i| F::from_u64(seed * 8 + i as u64));
            let tr = generate_trace_rows::<
                F,
                GenericPoseidon2LinearLayersGoldilocks,
                PW,
                SBOX_DEG,
                SBOX_REG,
                HALF,
                PARTIAL,
            >(vec![st], &drawn, 0);
            let cols: &P2Cols<F> = tr.values.as_slice().borrow();
            assert_eq!(
                permute(st),
                cols.ending_full_rounds[HALF - 1].post,
                "input {seed}"
            );
        }
    }
}
