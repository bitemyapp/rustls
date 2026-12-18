//! Subtrees of a Merkle Tree, and the inclusion proofs for their entries.
//!
//! Section numbers refer to draft-ietf-plants-merkle-tree-certs-09.

use super::index;
use crate::crypto::hash::{Hash, Output};

/// A valid subtree `[start, end)` of a Merkle Tree (Section 4.1).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) struct Subtree {
    start: u64,
    end: u64,
}

impl Subtree {
    /// The subtree `[start, end)`, if that is a valid subtree.
    pub(super) fn new(start: u64, end: u64) -> Option<Self> {
        index::is_valid_subtree(start, end).then_some(Self { start, end })
    }

    /// Evaluates a subtree inclusion proof (Section 4.3.2).
    ///
    /// `proof` is taken to show that the entry at `index`, whose hash is `entry_hash`, is in
    /// this subtree. If it has the form of such a proof, this returns the hash that the
    /// subtree must have for the proof to hold. The caller decides whether the subtree has
    /// that hash.
    ///
    /// `formal/merkle-tree-certs` proves, in Lean, that this procedure computes what the one
    /// in Section 4.3.2 does (`Mtc.walk_eq_evalLoop`), and that only a hash collision lets
    /// it return the hash of a subtree for an entry which that subtree does not hold at
    /// `index` (`Mtc.evaluate_sound_entry`). The loop below is `Mtc.walk`.
    pub(super) fn evaluate_inclusion_proof(
        &self,
        hash: &dyn Hash,
        index: u64,
        entry_hash: Output,
        proof: &[u8],
    ) -> Option<Output> {
        if index < self.start || index >= self.end {
            return None;
        }

        let hash_len = hash.output_len();
        if hash_len == 0 || hash_len > Output::MAX_LEN {
            return None;
        }

        let mut siblings = proof.chunks_exact(hash_len);
        if !siblings.remainder().is_empty() {
            return None;
        }

        // The positions, in the current level of the subtree, of the node that `current` is
        // the hash of, and of the last node. Both count from the subtree's left edge.
        let mut node = index - self.start;
        let mut last = self.end - self.start - 1;
        let mut current = entry_hash;
        while last != 0 {
            if index::sibling_on_left(node) {
                current = hash_children(hash, siblings.next()?, current.as_ref())?;
            } else if index::sibling_on_right(node, last) {
                current = hash_children(hash, current.as_ref(), siblings.next()?)?;
            }

            node >>= 1;
            last >>= 1;
        }

        match siblings.next() {
            None => Some(current),
            Some(_) => None,
        }
    }

    pub(super) fn start(&self) -> u64 {
        self.start
    }

    pub(super) fn end(&self) -> u64 {
        self.end
    }
}

/// The hash of a node of a Merkle Tree, from the hashes of its two children:
/// `HASH(0x01 || left || right)` (RFC 9162, Section 2.1.1).
fn hash_children(hash: &dyn Hash, left: &[u8], right: &[u8]) -> Option<Output> {
    let mut buffer = [0u8; 1 + 2 * Output::MAX_LEN];
    let (prefix, rest) = buffer.split_first_mut()?;
    *prefix = NODE_PREFIX;
    rest.get_mut(..left.len())?
        .copy_from_slice(left);
    rest.get_mut(left.len()..left.len() + right.len())?
        .copy_from_slice(right);

    Some(hash.hash(buffer.get(..1 + left.len() + right.len())?))
}

/// What the hash of a log entry starts with, to tell it from the hash of a node.
pub(super) const LEAF_PREFIX: u8 = 0x00;
const NODE_PREFIX: u8 = 0x01;

#[cfg(test)]
pub(super) mod tests {
    use alloc::string::String;
    use alloc::vec::Vec;
    use core::fmt::Write;
    use std::format;

    use super::*;
    use crate::crypto::test_provider::SHA256;

    /// A Merkle Tree, written from RFC 9162 by recursion from the root down.
    ///
    /// The draft's Appendix C.1.1 asks relying parties to test against a tree implemented in
    /// test code. This one shares nothing with the code under test but the hash function.
    pub(in crate::webpki::mtc) struct ReferenceTree<'a> {
        pub(in crate::webpki::mtc) hash: &'a dyn Hash,
        pub(in crate::webpki::mtc) entries: Vec<Vec<u8>>,
    }

    impl ReferenceTree<'_> {
        /// `MTH(D[start:end])` (RFC 9162, Section 2.1.1).
        pub(in crate::webpki::mtc) fn subtree_hash(&self, start: usize, end: usize) -> Vec<u8> {
            mth(self.hash, &self.entries[start..end])
        }

        /// The subtree inclusion proof for entry `index` of `[start, end)` (Section 4.3):
        /// `PATH(index - start, D[start:end])` (RFC 9162, Section 2.1.3.1).
        pub(in crate::webpki::mtc) fn inclusion_proof(
            &self,
            start: usize,
            end: usize,
            index: usize,
        ) -> Vec<Vec<u8>> {
            path(self.hash, index - start, &self.entries[start..end])
        }
    }

    fn mth(hash: &dyn Hash, entries: &[Vec<u8>]) -> Vec<u8> {
        match entries {
            [] => hash.hash(&[]).as_ref().to_vec(),
            [entry] => hash
                .hash(&[&[LEAF_PREFIX][..], entry].concat())
                .as_ref()
                .to_vec(),
            _ => {
                let (left, right) = entries.split_at(split_point(entries.len()));
                hash.hash(&[&[NODE_PREFIX][..], &mth(hash, left), &mth(hash, right)].concat())
                    .as_ref()
                    .to_vec()
            }
        }
    }

    fn path(hash: &dyn Hash, m: usize, entries: &[Vec<u8>]) -> Vec<Vec<u8>> {
        if entries.len() <= 1 {
            return Vec::new();
        }

        let k = split_point(entries.len());
        let (left, right) = entries.split_at(k);
        let mut proof;
        if m < k {
            proof = path(hash, m, left);
            proof.push(mth(hash, right));
        } else {
            proof = path(hash, m - k, right);
            proof.push(mth(hash, left));
        }
        proof
    }

    /// The largest power of two smaller than `n`, for `n > 1`.
    fn split_point(n: usize) -> usize {
        let mut k = 1;
        while 2 * k < n {
            k *= 2;
        }
        k
    }

    /// Whether `[start, end)` is a valid subtree, as Section 4.1 words it.
    fn valid_by_definition(start: u128, end: u128) -> bool {
        start <= end && start % (end - start).next_power_of_two() == 0
    }

    fn hex(bytes: &[u8]) -> String {
        bytes
            .iter()
            .fold(String::new(), |mut out, byte| {
                write!(out, "{byte:02x}").unwrap();
                out
            })
    }

    /// The tree of Appendix C.1: `d[i]` is the byte `i`.
    fn test_vector_tree() -> ReferenceTree<'static> {
        ReferenceTree {
            hash: SHA256,
            entries: (0..=TEST_VECTOR_SIZE as u8)
                .map(|i| Vec::from([i]))
                .collect(),
        }
    }

    const TEST_VECTOR_SIZE: usize = 130;

    /// Appendix C.1.1: the subtree validity check, and the reference tree.
    #[test]
    fn accumulated_subtree_hashes() {
        let tree = test_vector_tree();
        let mut lines = String::new();
        for end in 0..=TEST_VECTOR_SIZE {
            for start in 0..=end {
                if Subtree::new(start as u64, end as u64).is_some() {
                    let subtree_hash = hex(&tree.subtree_hash(start, end));
                    writeln!(lines, "[{start}, {end}) {subtree_hash}").unwrap();
                }
            }
        }

        assert_eq!(
            hex(SHA256.hash(lines.as_bytes()).as_ref()),
            "b82806ad4265bb151c1119c0f4db437bb4d1a1f887b3a7fba1cd4ebf552e3e81"
        );
    }

    /// Appendix C.1.2: every inclusion proof of every valid subtree evaluates to the subtree's
    /// hash, and no longer evaluates once it is truncated or extended.
    #[test]
    fn accumulated_inclusion_proofs() {
        let tree = test_vector_tree();
        let leaf = |index: usize| SHA256.hash(&[LEAF_PREFIX, index as u8]);

        let mut lines = String::new();
        for end in 0..=TEST_VECTOR_SIZE {
            for start in 0..=end {
                let Some(subtree) = Subtree::new(start as u64, end as u64) else {
                    continue;
                };
                let subtree_hash = tree.subtree_hash(start, end);

                for index in start..end {
                    let proof = tree.inclusion_proof(start, end, index);
                    write!(lines, "{index} [{start}, {end})").unwrap();
                    for sibling in &proof {
                        write!(lines, " {}", hex(sibling)).unwrap();
                    }
                    writeln!(lines).unwrap();

                    let proof = proof.concat();
                    let evaluate = |proof: &[u8]| {
                        subtree
                            .evaluate_inclusion_proof(SHA256, index as u64, leaf(index), proof)
                            .map(|hash| hash.as_ref().to_vec())
                    };

                    assert_eq!(evaluate(&proof).as_ref(), Some(&subtree_hash));

                    // Step 3: truncated by one byte, and by a whole hash.
                    if !proof.is_empty() {
                        assert_eq!(evaluate(&proof[..proof.len() - 1]), None);
                        assert_eq!(evaluate(&proof[..proof.len() - 32]), None);
                    }

                    // Step 4: extended by one byte, and by a whole hash.
                    assert_eq!(evaluate(&[&proof[..], &[0]].concat()), None);
                    assert_eq!(evaluate(&[&proof[..], &[0; 32]].concat()), None);
                    assert_eq!(evaluate(&[&proof[..], &subtree_hash].concat()), None);

                    // The proof is for this entry, at this index, and no other.
                    if let Some(other) = (start..end).find(|other| *other != index) {
                        let moved = subtree
                            .evaluate_inclusion_proof(SHA256, other as u64, leaf(index), &proof)
                            .map(|hash| hash.as_ref().to_vec());
                        assert_ne!(moved.as_ref(), Some(&subtree_hash));

                        let swapped = subtree
                            .evaluate_inclusion_proof(SHA256, index as u64, leaf(other), &proof)
                            .map(|hash| hash.as_ref().to_vec());
                        assert_ne!(swapped.as_ref(), Some(&subtree_hash));
                    }
                }

                // An index outside the subtree.
                for index in [start.checked_sub(1), Some(end)]
                    .into_iter()
                    .flatten()
                {
                    assert!(
                        subtree
                            .evaluate_inclusion_proof(SHA256, index as u64, leaf(index), &[])
                            .is_none()
                    );
                }
            }
        }

        assert_eq!(
            hex(SHA256.hash(lines.as_bytes()).as_ref()),
            "ac2a8f989e44d99e399db448050ff5f19757df53cfb716aa81015d3955d8163f"
        );
    }

    /// The procedure of Section 4.3.2, against the subtrees of Appendix C.2 and others that
    /// no test can build a tree for.
    ///
    /// For such a subtree the hashes of a proof are made up. What is checked is that
    /// `Subtree::evaluate_inclusion_proof()` takes the same number of them as the draft's
    /// procedure, and combines them into the same hash.
    #[test]
    fn large_subtrees_evaluate_as_the_draft_says() {
        let subtrees = [
            (0, 1),
            (0, (1 << 47) + 1),
            (0, (1 << 48) - 1),
            (0, 1 << 48),
            (0, (1 << 62) + 1),
            (0, (1 << 63) - 1),
            (0, 1 << 63),
            (0, (1 << 63) + 1),
            (0, u64::MAX),
            ((1 << 48) - 1, 1 << 48),
            (1 << 47, (1 << 47) + (1 << 46) + 1),
            (3 << 40, (3 << 40) + (1 << 40) - 5),
            (1 << 63, (1 << 63) + (1 << 62) + 5),
            (1 << 63, u64::MAX),
            (u64::MAX - 1, u64::MAX),
            (u64::MAX - 7, u64::MAX),
        ];

        let hashes = (0..70u8)
            .map(|i| SHA256.hash(&[i]).as_ref().to_vec())
            .collect::<Vec<_>>();
        let entry_hash = || SHA256.hash(b"entry");

        for (start, end) in subtrees {
            let subtree = Subtree::new(start, end).unwrap();
            let len = end - start;
            let offsets = [
                Some(0),
                Some(1),
                Some(len / 3),
                (len / 2).checked_sub(1),
                Some(len / 2),
                Some((len - 1) / 2 + 1),
                Some(0x5555_5555_5555_5555 % len),
                Some(0xaaaa_aaaa_aaaa_aaaa % len),
                len.checked_sub(2),
                Some(len - 1),
            ];

            for offset in offsets
                .into_iter()
                .flatten()
                .filter(|offset| *offset < len)
            {
                let index = start + offset;

                let mut accepted = 0;
                for proof_len in 0..=hashes.len() {
                    let proof = &hashes[..proof_len];
                    let expected = draft_procedure(start, end, index, entry_hash().as_ref(), proof);
                    let evaluated = subtree
                        .evaluate_inclusion_proof(SHA256, index, entry_hash(), &proof.concat())
                        .map(|hash| hash.as_ref().to_vec());
                    assert_eq!(
                        evaluated, expected,
                        "entry {index} of [{start}, {end}) with {proof_len} hashes"
                    );
                    accepted += usize::from(expected.is_some());
                }

                // A proof has one hash for each level of the tree at which the entry's
                // ancestor has a sibling.
                assert_eq!(accepted, 1, "entry {index} of [{start}, {end})");
            }
        }
    }

    /// Steps 2 to 6 of Section 4.3.2, as the draft writes them.
    fn draft_procedure(
        start: u64,
        end: u64,
        index: u64,
        entry_hash: &[u8],
        inclusion_proof: &[Vec<u8>],
    ) -> Option<Vec<u8>> {
        let hash = |left: &[u8], right: &[u8]| {
            SHA256
                .hash(&[&[0x01][..], left, right].concat())
                .as_ref()
                .to_vec()
        };

        let mut r#fn = index - start;
        let mut sn = end - start - 1;
        let mut r = entry_hash.to_vec();
        for p in inclusion_proof {
            if sn == 0 {
                return None;
            }

            if r#fn & 1 == 1 || r#fn == sn {
                r = hash(p, &r);
                while r#fn & 1 == 0 {
                    r#fn >>= 1;
                    sn >>= 1;
                }
            } else {
                r = hash(&r, p);
            }

            r#fn >>= 1;
            sn >>= 1;
        }

        match sn {
            0 => Some(r),
            _ => None,
        }
    }

    /// Appendix C.2.1.
    #[test]
    fn subtree_validity_at_the_edges_of_u64() {
        let valid = [
            (0, (1 << 47) + 1),
            (0, (1 << 48) - 1),
            (0, (1 << 62) + 1),
            (0, (1 << 63) - 1),
            (0, (1 << 63) + 1),
            (0, u64::MAX),
        ];
        for (start, end) in valid {
            assert!(Subtree::new(start, end).is_some(), "[{start}, {end})");
        }

        let invalid = [
            (1 << 46, (1 << 47) + 1),
            (1 << 46, (1 << 48) - 1),
            (1 << 61, (1 << 62) + 1),
            (1 << 61, (1 << 63) - 1),
            (1 << 62, (1 << 63) + 1),
            (1 << 62, u64::MAX),
        ];
        for (start, end) in invalid {
            assert!(Subtree::new(start, end).is_none(), "[{start}, {end})");
        }
    }

    /// The validity check against the definition of Section 4.1, in arithmetic that cannot
    /// overflow, around every power of two and for every small subtree.
    #[test]
    fn subtree_validity_matches_the_definition() {
        let mut interesting = Vec::from([0u64, u64::MAX]);
        for bit in 0..64 {
            let power = 1u64 << bit;
            interesting.extend([power - 1, power, power.wrapping_add(1)]);
            interesting.push(power.wrapping_mul(3));
        }

        for &start in &interesting {
            for &end in &interesting {
                assert_eq!(
                    Subtree::new(start, end).is_some(),
                    valid_by_definition(u128::from(start), u128::from(end)),
                    "[{start}, {end})"
                );
            }
        }

        for end in 0..512u64 {
            for start in 0..=end + 1 {
                assert_eq!(
                    Subtree::new(start, end).is_some(),
                    valid_by_definition(u128::from(start), u128::from(end)),
                    "[{start}, {end})"
                );
            }
        }
    }

    #[test]
    fn subtree_accessors() {
        let subtree = Subtree::new(8, 13).unwrap();
        assert_eq!((subtree.start(), subtree.end()), (8, 13));
        assert_eq!(format!("{subtree:?}"), "Subtree { start: 8, end: 13 }");
    }
}
