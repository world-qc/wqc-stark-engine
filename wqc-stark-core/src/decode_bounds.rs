//! Bounds on the counts a decoder reads from untrusted proof bytes.
//!
//! A count in a proof is the prover's. A decoder that reserves room for it
//! before reading the items asks the allocator for whatever the prover wrote,
//! and an allocation the host cannot make aborts the process: Rust does not
//! unwind on it, so the FFI's `catch_unwind` does not stop it. Each decoder
//! therefore checks a count against the bytes left before it allocates.

/// Whether `count` items of at least `min_item_bytes` each fit in what is left
/// of `bytes` after `cursor`. A count that does not fit cannot be read anyway,
/// so refusing it changes no outcome; it only refuses before the allocation.
pub(crate) fn count_fits(bytes: &[u8], cursor: usize, count: u32, min_item_bytes: usize) -> bool {
    let remaining = bytes.len().saturating_sub(cursor);
    (count as usize)
        .checked_mul(min_item_bytes)
        .is_some_and(|need| need <= remaining)
}

#[cfg(test)]
mod tests {
    use super::count_fits;

    #[test]
    fn a_count_fits_only_what_the_bytes_can_hold() {
        let bytes = [0u8; 20];
        assert!(count_fits(&bytes, 4, 2, 8));
        assert!(!count_fits(&bytes, 4, 3, 8));
        assert!(count_fits(&bytes, 20, 0, 8));
        assert!(!count_fits(&bytes, 25, 1, 1));
        assert!(!count_fits(&bytes, 0, u32::MAX, 16));
    }
}
