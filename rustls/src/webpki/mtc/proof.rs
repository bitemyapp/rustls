//! Reading the `MTCProof` that a Merkle Tree certificate carries where a signature would be.
//!
//! Section numbers refer to draft-ietf-plants-merkle-tree-certs-09.

use super::verify::Rejected;
use crate::msgs::Reader;

/// An `MTCProof` (Section 6.2), whose every length and ordering rule has been checked.
///
/// ```text
/// struct {
///     MTCLogEntryExtension extensions<0..2^16-1>;
///     uint48 start;
///     uint48 end;
///     opaque inclusion_proof<0..2^16-1>;
///     Cosignature signatures<0..2^24-1>;
/// } MTCProof;
/// ```
#[derive(Debug)]
pub(super) struct Proof<'a> {
    /// The `extensions` field as it is encoded, with its length.
    ///
    /// The log entry starts with these bytes, so they are part of what the proof covers.
    pub(super) extensions: &'a [u8],
    pub(super) start: u64,
    pub(super) end: u64,
    /// The hashes of the inclusion proof, one after the other.
    pub(super) inclusion_proof: &'a [u8],
    /// The `signatures` field, without its length.
    signatures: &'a [u8],
}

impl<'a> Proof<'a> {
    /// Reads an `MTCProof` that takes up all of `encoding`.
    pub(super) fn read(encoding: &'a [u8]) -> Result<Self, Rejected> {
        let mut reader = Reader::new(encoding);

        let extensions_len = read_len::<2>(&mut reader)?;
        let extensions = reader
            .sub(extensions_len)
            .map_err(|_| Rejected::Proof)?;
        check_extensions(extensions)?;
        let extensions = encoding
            .get(..2 + extensions_len)
            .ok_or(Rejected::Proof)?;

        let start = read_uint::<6>(&mut reader)?;
        let end = read_uint::<6>(&mut reader)?;

        let inclusion_proof_len = read_len::<2>(&mut reader)?;
        let inclusion_proof = reader
            .take(inclusion_proof_len)
            .ok_or(Rejected::Proof)?;

        let signatures_len = read_len::<3>(&mut reader)?;
        let signatures = reader
            .take(signatures_len)
            .ok_or(Rejected::Proof)?;
        if reader.any_left() {
            return Err(Rejected::Proof);
        }

        check_cosignatures(signatures)?;

        Ok(Self {
            extensions,
            start,
            end,
            inclusion_proof,
            signatures,
        })
    }

    /// The cosignatures of the subtree, in ascending order of cosigner ID. No two have the
    /// same cosigner ID.
    pub(super) fn cosignatures(&self) -> Cosignatures<'a> {
        Cosignatures(Reader::new(self.signatures))
    }
}

/// One signature of a subtree (Section 6.2).
///
/// ```text
/// struct {
///     TrustAnchorID cosigner_id;
///     opaque signature<0..2^16-1>;
/// } Cosignature;
/// ```
#[derive(Debug, Eq, PartialEq)]
pub(super) struct Cosignature<'a> {
    /// The binary representation of the cosigner's trust anchor ID.
    pub(super) cosigner_id: &'a [u8],
    pub(super) signature: &'a [u8],
}

impl<'a> Cosignature<'a> {
    fn read(reader: &mut Reader<'a>) -> Result<Self, Rejected> {
        // `opaque TrustAnchorID<1..2^8-1>`
        let id_len = read_len::<1>(reader)?;
        if id_len == 0 {
            return Err(Rejected::Proof);
        }
        let cosigner_id = reader
            .take(id_len)
            .ok_or(Rejected::Proof)?;

        let signature_len = read_len::<2>(reader)?;
        let signature = reader
            .take(signature_len)
            .ok_or(Rejected::Proof)?;

        Ok(Self {
            cosigner_id,
            signature,
        })
    }
}

/// The cosignatures of an [`Proof`].
pub(super) struct Cosignatures<'a>(Reader<'a>);

impl<'a> Iterator for Cosignatures<'a> {
    type Item = Cosignature<'a>;

    fn next(&mut self) -> Option<Self::Item> {
        // `Proof::read()` read every cosignature once already.
        match self.0.any_left() {
            true => Cosignature::read(&mut self.0).ok(),
            false => None,
        }
    }
}

/// Checks a list of `MTCLogEntryExtension` (Section 5.2.1).
///
/// ```text
/// struct {
///     MTCLogEntryExtensionType extension_type;
///     opaque extension_data<0..2^16-1>;
/// } MTCLogEntryExtension;
/// ```
///
/// The extensions have to be in ascending order of type, and no two may have the same type.
/// This draft defines no extension, and a relying party ignores the ones it does not know
/// (Section 12.5), so their contents are not looked at.
fn check_extensions(mut extensions: Reader<'_>) -> Result<(), Rejected> {
    let mut previous = None;
    while extensions.any_left() {
        let extension_type = read_uint::<2>(&mut extensions)?;
        let data_len = read_len::<2>(&mut extensions)?;
        extensions
            .take(data_len)
            .ok_or(Rejected::Proof)?;

        if previous.is_some_and(|previous| previous >= extension_type) {
            return Err(Rejected::ExtensionOrder);
        }
        previous = Some(extension_type);
    }

    Ok(())
}

/// Checks a list of `Cosignature` (Section 6.2).
///
/// Each cosigner ID has to come strictly after the one before it, where a shorter ID comes
/// before a longer one and IDs of one length are ordered as byte strings. That rules out
/// two cosignatures from one cosigner.
fn check_cosignatures(signatures: &[u8]) -> Result<(), Rejected> {
    let mut reader = Reader::new(signatures);
    let mut previous: Option<&[u8]> = None;
    while reader.any_left() {
        let id = Cosignature::read(&mut reader)?.cosigner_id;
        if previous.is_some_and(|previous| (previous.len(), previous) >= (id.len(), id)) {
            return Err(Rejected::CosignatureOrder);
        }
        previous = Some(id);
    }

    Ok(())
}

/// Reads an unsigned integer of `N` bytes, most significant byte first. `N` is at most 8.
fn read_uint<const N: usize>(reader: &mut Reader<'_>) -> Result<u64, Rejected> {
    let bytes = reader
        .take_array::<N>("uint")
        .map_err(|_| Rejected::Proof)?;
    Ok(bytes
        .iter()
        .fold(0, |value, byte| (value << 8) | u64::from(*byte)))
}

/// Reads the length of what follows, as an unsigned integer of `N` bytes.
fn read_len<const N: usize>(reader: &mut Reader<'_>) -> Result<usize, Rejected> {
    usize::try_from(read_uint::<N>(reader)?).map_err(|_| Rejected::Proof)
}

#[cfg(test)]
pub(super) mod tests {
    use alloc::vec::Vec;
    use std::vec;

    use super::*;

    /// Encodes an `MTCProof`, without checking any of its rules.
    pub(in crate::webpki::mtc) fn encode(
        extensions: &[(u16, &[u8])],
        start: u64,
        end: u64,
        inclusion_proof: &[u8],
        cosignatures: &[(&[u8], &[u8])],
    ) -> Vec<u8> {
        let mut extension_list = Vec::new();
        for (extension_type, data) in extensions {
            extension_list.extend(extension_type.to_be_bytes());
            extension_list.extend((data.len() as u16).to_be_bytes());
            extension_list.extend(*data);
        }

        let mut signature_list = Vec::new();
        for (cosigner_id, signature) in cosignatures {
            signature_list.push(cosigner_id.len() as u8);
            signature_list.extend(*cosigner_id);
            signature_list.extend((signature.len() as u16).to_be_bytes());
            signature_list.extend(*signature);
        }

        let mut out = Vec::new();
        out.extend((extension_list.len() as u16).to_be_bytes());
        out.extend(extension_list);
        out.extend(&start.to_be_bytes()[2..]);
        out.extend(&end.to_be_bytes()[2..]);
        out.extend((inclusion_proof.len() as u16).to_be_bytes());
        out.extend(inclusion_proof);
        out.extend(&(signature_list.len() as u32).to_be_bytes()[1..]);
        out.extend(signature_list);
        out
    }

    #[test]
    fn reads_every_field() {
        let encoding = encode(
            &[(1, b"one"), (0xffff, b"")],
            0x0102_0304_0506,
            0xffff_ffff_ffff,
            &[0xaa; 64],
            &[(&[9], b"short"), (&[1, 2], b""), (&[1, 3], b"last")],
        );
        let proof = Proof::read(&encoding).unwrap();

        assert_eq!(
            proof.extensions,
            &[
                0x00, 0x0b, 0x00, 0x01, 0x00, 0x03, b'o', b'n', b'e', 0xff, 0xff, 0x00, 0x00
            ]
        );
        assert_eq!(proof.start, 0x0102_0304_0506);
        assert_eq!(proof.end, 0xffff_ffff_ffff);
        assert_eq!(proof.inclusion_proof, &[0xaa; 64]);
        assert_eq!(
            proof.cosignatures().collect::<Vec<_>>(),
            vec![
                Cosignature {
                    cosigner_id: &[9],
                    signature: b"short"
                },
                Cosignature {
                    cosigner_id: &[1, 2],
                    signature: b""
                },
                Cosignature {
                    cosigner_id: &[1, 3],
                    signature: b"last"
                },
            ]
        );
    }

    #[test]
    fn reads_the_smallest_proof() {
        let encoding = encode(&[], 0, 0, &[], &[]);
        assert_eq!(encoding, [0; 19]);

        let proof = Proof::read(&encoding).unwrap();
        assert_eq!(proof.extensions, &[0, 0]);
        assert_eq!((proof.start, proof.end), (0, 0));
        assert!(proof.inclusion_proof.is_empty());
        assert_eq!(proof.cosignatures().count(), 0);
    }

    #[test]
    fn rejects_truncation_and_trailing_data() {
        let encoding = encode(
            &[(7, b"data")],
            8,
            13,
            &[0xbb; 32],
            &[(&[1], b"signature"), (&[2], b"another")],
        );
        Proof::read(&encoding).unwrap();

        for len in 0..encoding.len() {
            assert_eq!(
                Proof::read(&encoding[..len]).unwrap_err(),
                Rejected::Proof,
                "{len}"
            );
        }

        let mut extended = encoding;
        extended.push(0);
        assert_eq!(Proof::read(&extended).unwrap_err(), Rejected::Proof);
    }

    #[test]
    fn rejects_inner_lengths_that_do_not_fit() {
        // An extension whose data runs past the end of the list.
        let mut encoding = encode(&[(7, b"data")], 0, 1, &[], &[]);
        encoding[5] += 1;
        assert_eq!(Proof::read(&encoding).unwrap_err(), Rejected::Proof);

        // A list that ends in the middle of an extension's header.
        let mut encoding = encode(&[], 0, 1, &[], &[]);
        encoding.splice(0..2, [0x00, 0x03, 0x00, 0x07, 0x00]);
        assert_eq!(Proof::read(&encoding).unwrap_err(), Rejected::Proof);

        // A cosignature whose signature runs past the end of the list.
        let mut encoding = encode(&[], 0, 1, &[], &[(&[1], b"signature")]);
        let last = encoding.len() - 1;
        encoding[last - b"signature".len()] += 1;
        assert_eq!(Proof::read(&encoding).unwrap_err(), Rejected::Proof);

        // A cosigner ID of no bytes.
        let encoding = encode(&[], 0, 1, &[], &[(&[], b"signature")]);
        assert_eq!(Proof::read(&encoding).unwrap_err(), Rejected::Proof);
    }

    #[test]
    fn extensions_are_in_ascending_order() {
        for (extensions, expected) in [
            (&[(0, &b""[..])][..], Ok(())),
            (&[(0, &b""[..]), (1, b"")], Ok(())),
            (&[(3, &b"abc"[..]), (0x100, b""), (0xffff, b"x")], Ok(())),
            (&[(1, &b""[..]), (1, b"")], Err(Rejected::ExtensionOrder)),
            (&[(1, &b"a"[..]), (1, b"b")], Err(Rejected::ExtensionOrder)),
            (&[(2, &b""[..]), (1, b"")], Err(Rejected::ExtensionOrder)),
            // Ordered as numbers, not by their low byte.
            (&[(0x00ff, &b""[..]), (0x0100, b"")], Ok(())),
            (
                &[(0x0100, &b""[..]), (0x00ff, b"")],
                Err(Rejected::ExtensionOrder),
            ),
        ] {
            let encoding = encode(extensions, 0, 1, &[], &[]);
            assert_eq!(
                Proof::read(&encoding).map(|_| ()),
                expected,
                "{extensions:?}"
            );
        }
    }

    #[test]
    fn cosignatures_are_in_ascending_order() {
        for (ids, expected) in [
            (&[&[1u8][..]][..], Ok(())),
            (&[&[1u8][..], &[2]], Ok(())),
            // Shorter IDs come first, whatever their bytes.
            (&[&[0xffu8][..], &[0, 0]], Ok(())),
            (&[&[0u8, 0][..], &[0xff]], Err(Rejected::CosignatureOrder)),
            // IDs of one length are ordered as byte strings.
            (&[&[1u8, 0xff][..], &[2, 0]], Ok(())),
            (
                &[&[2u8, 0][..], &[1, 0xff]],
                Err(Rejected::CosignatureOrder),
            ),
            // Duplicates.
            (&[&[1u8][..], &[1]], Err(Rejected::CosignatureOrder)),
            (&[&[1u8][..], &[2], &[2]], Err(Rejected::CosignatureOrder)),
            (
                &[&[1u8][..], &[1, 0], &[1, 0]],
                Err(Rejected::CosignatureOrder),
            ),
            (&[&[1u8][..], &[2], &[1, 0], &[1, 1], &[0, 0, 0]], Ok(())),
        ] {
            let cosignatures = ids
                .iter()
                .map(|id| (*id, &b"signature"[..]))
                .collect::<Vec<_>>();
            let encoding = encode(&[], 0, 1, &[], &cosignatures);
            assert_eq!(Proof::read(&encoding).map(|_| ()), expected, "{ids:?}");
        }
    }
}
