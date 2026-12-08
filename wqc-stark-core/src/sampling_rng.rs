//! The sampling PRNG that wqc-core draws shots with and the verifiers replay
//! (zk-STARK.md, "Sampling PRNG"). It is defined here, not by a `rand` type, so
//! that every build of every party draws the same numbers from the same seed:
//! `rand` does not promise its generators or its conversions stay the same
//! across versions.
//!
//! - The stream is the ChaCha20 block function of RFC 8439 §2.3, with a key of
//!   the seed's 8 little-endian bytes followed by 24 zero bytes, a zero nonce,
//!   and a block counter from 0.
//! - Draw `i` is bytes `8i .. 8i+8` of the stream, read little-endian.
//! - A uniform number in `[0, 1)` is a draw's top 53 bits times 2⁻⁵³.
//! - An index below `n` is `(draw · n) >> 64`.

/// ChaCha20 quarter round (RFC 8439 §2.1).
#[inline(always)]
fn quarter(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize) {
    s[a] = s[a].wrapping_add(s[b]);
    s[d] = (s[d] ^ s[a]).rotate_left(16);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_left(12);
    s[a] = s[a].wrapping_add(s[b]);
    s[d] = (s[d] ^ s[a]).rotate_left(8);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_left(7);
}

/// The ChaCha20 block function (RFC 8439 §2.3): 16 words of keystream.
fn chacha20_block(key: &[u32; 8], counter: u32, nonce: &[u32; 3]) -> [u32; 16] {
    let mut init = [0u32; 16];
    init[..4].copy_from_slice(&[0x6170_7865, 0x3320_646e, 0x7962_2d32, 0x6b20_6574]);
    init[4..12].copy_from_slice(key);
    init[12] = counter;
    init[13..].copy_from_slice(nonce);
    let mut s = init;
    for _ in 0..10 {
        quarter(&mut s, 0, 4, 8, 12);
        quarter(&mut s, 1, 5, 9, 13);
        quarter(&mut s, 2, 6, 10, 14);
        quarter(&mut s, 3, 7, 11, 15);
        quarter(&mut s, 0, 5, 10, 15);
        quarter(&mut s, 1, 6, 11, 12);
        quarter(&mut s, 2, 7, 8, 13);
        quarter(&mut s, 3, 4, 9, 14);
    }
    for (w, i) in s.iter_mut().zip(init) {
        *w = w.wrapping_add(i);
    }
    s
}

/// The sampling PRNG of one seed. See the module documentation.
#[derive(Clone, Debug)]
pub struct SamplingRng {
    key: [u32; 8],
    counter: u32,
    block: [u32; 16],
    /// The next draw in `block`, 0 to 8; 8 when the block is spent.
    next: usize,
}

impl SamplingRng {
    pub fn new(seed: u64) -> Self {
        let mut key = [0u32; 8];
        key[0] = seed as u32;
        key[1] = (seed >> 32) as u32;
        Self {
            key,
            counter: 0,
            block: [0; 16],
            next: 8,
        }
    }

    /// The next 64-bit draw. A stream holds 2³⁵ draws; the counter wraps after
    /// that, far past any sub-task's shots.
    pub fn next_u64(&mut self) -> u64 {
        if self.next == 8 {
            self.block = chacha20_block(&self.key, self.counter, &[0; 3]);
            self.counter = self.counter.wrapping_add(1);
            self.next = 0;
        }
        let i = 2 * self.next;
        self.next += 1;
        u64::from(self.block[i]) | u64::from(self.block[i + 1]) << 32
    }

    /// A uniform number in `[0, 1)`: the draw's top 53 bits times 2⁻⁵³.
    pub fn uniform(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 * (1.0 / (1u64 << 53) as f64)
    }

    /// An index below `n`: `(draw · n) >> 64`, for `n ≥ 1`. Each index is off
    /// uniform by at most `n / 2⁶⁴`.
    pub fn below(&mut self, n: u64) -> u64 {
        ((u128::from(self.next_u64()) * u128::from(n)) >> 64) as u64
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn words(hex: &str) -> Vec<u32> {
        let bytes = hex::decode(hex.replace([' ', '\n'], "")).unwrap();
        bytes
            .chunks(4)
            .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
            .collect()
    }

    /// RFC 8439 §2.3.2: key 00 01 … 1f, nonce 00:00:00:09:00:00:00:4a:00:00:00:00,
    /// counter 1.
    #[test]
    fn block_function_matches_rfc_8439() {
        let key: [u32; 8] =
            words("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f")
                .try_into()
                .unwrap();
        let nonce: [u32; 3] = words("000000090000004a00000000").try_into().unwrap();
        let want = words(
            "10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4e
             d2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e",
        );
        assert_eq!(chacha20_block(&key, 1, &nonce).to_vec(), want);
    }

    /// RFC 8439 A.1 test vector #1: the all-zero key and nonce, counter 0. Its
    /// first 64 bytes are seed 0's first eight draws.
    #[test]
    fn seed_zero_is_the_all_zero_key() {
        let want = words(
            "76b8e0ada0f13d90405d6ae55386bd28bdd219b8a08ded1aa836efcc8b770dc7
             da41597c5157488d7724e03fb8d84a376a43b8f41518a11cc387b669b2ee6586",
        );
        let mut rng = SamplingRng::new(0);
        for i in 0..8 {
            let draw = u64::from(want[2 * i]) | u64::from(want[2 * i + 1]) << 32;
            assert_eq!(rng.next_u64(), draw, "draw {i}");
        }
        // RFC 8439 A.1 test vector #2's counter-1 block starts the next one.
        assert_eq!(rng.next_u64() as u32, 0xbee7_079f, "draw 8 low word");
    }

    /// The seed goes into the key's first two words, little-endian.
    #[test]
    fn seed_is_the_keys_first_eight_bytes() {
        let seed = 0x0123_4567_89ab_cdef_u64;
        let mut key = [0u32; 8];
        key[0] = 0x89ab_cdef;
        key[1] = 0x0123_4567;
        let block = chacha20_block(&key, 0, &[0; 3]);
        let mut rng = SamplingRng::new(seed);
        assert_eq!(
            rng.next_u64(),
            u64::from(block[0]) | u64::from(block[1]) << 32
        );
    }

    #[test]
    fn uniform_and_below_use_the_whole_draw() {
        let mut a = SamplingRng::new(7);
        let mut b = SamplingRng::new(7);
        for _ in 0..100 {
            let w = a.next_u64();
            assert_eq!(b.uniform(), (w >> 11) as f64 / (1u64 << 53) as f64);
        }
        for n in [1u64, 2, 3, 1000] {
            let w = a.next_u64();
            let i = b.below(n);
            assert_eq!(i, ((u128::from(w) * u128::from(n)) >> 64) as u64);
            assert!(i < n);
        }
    }
}
