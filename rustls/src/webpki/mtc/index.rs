//! Index arithmetic for Merkle Tree Certificates.
//!
//! Section numbers refer to draft-ietf-plants-merkle-tree-certs-09.
//!
//! The functions in this file are checked against a Lean 4 specification by Anneal, which
//! compiles this file by itself, as the root of a crate. For that it has to stay free of
//! dependencies, including on the rest of rustls, and within what Anneal models most
//! closely: integers and `bool`, passed by value. `formal/merkle-tree-certs` holds the
//! specification and the proofs, and says what they do and do not cover.

/// Whether `[start, end)` is a valid subtree (Section 4.1).
///
/// A subtree is valid if `start <= end`, and `start` is a multiple of
/// `BIT_CEIL(end - start)`. `BIT_CEIL(end - start)` can be `2^64`, so the test is made in
/// another form: for a subtree that is not empty, the low `BIT_WIDTH(end - start - 1)` bits
/// of `start` are zero.
pub(crate) fn is_valid_subtree(start: u64, end: u64) -> bool {
    if start >= end {
        // The empty subtree `[x, x)` is valid for every `x`.
        return start == end;
    }

    start & low_mask(end - start - 1) == 0
}

/// Whether the node at position `index` of a level of a Merkle Tree has its sibling on its
/// left: whether it is a right child (Appendix B.1).
pub(crate) fn sibling_on_left(index: u64) -> bool {
    index & 1 == 1
}

/// Whether the node at position `index` of a level of a Merkle Tree has its sibling on its
/// right: whether it is a left child, and is not the node at position `last`, the last of
/// its level.
///
/// The last node of a level, when it is a left child, has no sibling. Its parent takes its
/// hash (Appendix B.1).
pub(crate) fn sibling_on_right(index: u64, last: u64) -> bool {
    index & 1 == 0 && index < last
}

/// The index, in its issuance log, of the entry a certificate serial number names
/// (Section 6.2): the low 48 bits.
pub(crate) fn entry_index(serial: u64) -> u64 {
    serial & ((1 << INDEX_BITS) - 1)
}

/// The number of the issuance log a certificate serial number names (Section 6.2): the
/// bits above the low 48.
pub(crate) fn log_number(serial: u64) -> u16 {
    (serial >> INDEX_BITS) as u16
}

/// A value with the low `BIT_WIDTH(x)` bits set, and no others.
fn low_mask(x: u64) -> u64 {
    // Copy the highest set bit of `x` into every position below it.
    let x = x | (x >> 1);
    let x = x | (x >> 2);
    let x = x | (x >> 4);
    let x = x | (x >> 8);
    let x = x | (x >> 16);
    x | (x >> 32)
}

/// The number of bits of a certificate serial number that hold the index of a log entry.
const INDEX_BITS: u32 = 48;
