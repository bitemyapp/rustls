//! Reading the parts of an X.509 certificate that a Merkle Tree Certificate proof covers.
//!
//! webpki parses certificates, but does not expose the encodings of the fields of a
//! `TBSCertificate`, which is what a log entry is built from.

use pki_types::{CertificateDer, SubjectPublicKeyInfoDer};

/// The fields of a DER `TBSCertificate`, as the slices of its encoding that the log entry
/// for the certificate is made of.
pub(super) struct TbsCertificate<'a> {
    /// The encoding of the `version` field, or nothing if the certificate has none.
    pub(super) version: &'a [u8],
    /// The contents of the `signature` field.
    pub(super) signature_algorithm: &'a [u8],
    /// The contents of the `issuer` field.
    pub(super) issuer: &'a [u8],
    /// The encodings of the `issuer`, `validity` and `subject` fields, which follow each other.
    pub(super) issuer_validity_subject: &'a [u8],
    /// The encoding of the `subjectPublicKeyInfo` field.
    pub(super) subject_public_key_info: &'a [u8],
    /// The encoding of the `algorithm` field of the `subjectPublicKeyInfo`.
    pub(super) subject_public_key_algorithm: &'a [u8],
    /// The encodings of every field after `subjectPublicKeyInfo`.
    pub(super) after_subject_public_key_info: &'a [u8],
    serial_number: &'a [u8],
}

impl<'a> TbsCertificate<'a> {
    /// Reads the encoding of a `TBSCertificate`.
    ///
    /// ```ASN.1
    /// TBSCertificate  ::=  SEQUENCE  {
    ///     version         [0]  EXPLICIT Version DEFAULT v1,
    ///     serialNumber         CertificateSerialNumber,
    ///     signature            AlgorithmIdentifier,
    ///     issuer               Name,
    ///     validity             Validity,
    ///     subject              Name,
    ///     subjectPublicKeyInfo SubjectPublicKeyInfo,
    ///     issuerUniqueID  [1]  IMPLICIT UniqueIdentifier OPTIONAL,
    ///     subjectUniqueID [2]  IMPLICIT UniqueIdentifier OPTIONAL,
    ///     extensions      [3]  EXPLICIT Extensions OPTIONAL }
    /// ```
    pub(super) fn read(encoding: &'a [u8]) -> Option<Self> {
        let mut outer = encoding;
        let mut fields = Tlv::read(&mut outer)?.contents_of(SEQUENCE)?;
        if !outer.is_empty() {
            return None;
        }

        let from_version = fields;
        let version = match fields.first() {
            Some(&VERSION) => {
                Tlv::read(&mut fields)?;
                &from_version[..from_version.len() - fields.len()]
            }
            _ => &[],
        };

        let serial_number = Tlv::read(&mut fields)?.contents_of(INTEGER)?;
        let signature_algorithm = Tlv::read(&mut fields)?.contents_of(SEQUENCE)?;

        let from_issuer = fields;
        let issuer = Tlv::read(&mut fields)?.contents_of(SEQUENCE)?;
        Tlv::read(&mut fields)?.contents_of(SEQUENCE)?;
        Tlv::read(&mut fields)?.contents_of(SEQUENCE)?;
        let issuer_validity_subject = &from_issuer[..from_issuer.len() - fields.len()];

        let from_spki = fields;
        let mut spki = Tlv::read(&mut fields)?.contents_of(SEQUENCE)?;
        let subject_public_key_info = &from_spki[..from_spki.len() - fields.len()];

        let from_algorithm = spki;
        Tlv::read(&mut spki)?.contents_of(SEQUENCE)?;
        let subject_public_key_algorithm = &from_algorithm[..from_algorithm.len() - spki.len()];

        Some(Self {
            version,
            signature_algorithm,
            issuer,
            issuer_validity_subject,
            subject_public_key_info,
            subject_public_key_algorithm,
            after_subject_public_key_info: fields,
            serial_number,
        })
    }

    /// The serial number of the certificate, if it is between 0 and 2<sup>64</sup>-1.
    pub(super) fn serial_number(&self) -> Option<u64> {
        serial_number(self.serial_number)
    }
}

/// The value of a certificate serial number, from the contents of its DER `INTEGER`, if it
/// is between 0 and 2<sup>64</sup>-1.
///
/// The serial number is not part of the log entry that a proof covers. An encoding that is
/// not the shortest one is refused, so that one entry cannot be presented as several
/// certificates that differ in how they write its serial number.
pub(super) fn serial_number(contents: &[u8]) -> Option<u64> {
    let magnitude = match contents {
        [] => return None,
        // Negative.
        [first, ..] if first & 0x80 != 0 => return None,
        [0x00] => contents,
        // A leading zero that the sign does not need.
        [0x00, second, ..] if second & 0x80 == 0 => return None,
        [0x00, magnitude @ ..] => magnitude,
        _ => contents,
    };

    let mut bytes = [0u8; 8];
    let unused = bytes
        .len()
        .checked_sub(magnitude.len())?;
    bytes[unused..].copy_from_slice(magnitude);
    Some(u64::from_be_bytes(bytes))
}

/// The contents of the `signatureAlgorithm` field of a certificate.
///
/// ```ASN.1
/// Certificate  ::=  SEQUENCE  {
///     tbsCertificate       TBSCertificate,
///     signatureAlgorithm   AlgorithmIdentifier,
///     signatureValue       BIT STRING  }
/// ```
pub(super) fn signature_algorithm<'a>(certificate: &'a CertificateDer<'_>) -> Option<&'a [u8]> {
    let mut outer = certificate.as_ref();
    let mut fields = Tlv::read(&mut outer)?.contents_of(SEQUENCE)?;
    Tlv::read(&mut fields)?.contents_of(SEQUENCE)?;
    Tlv::read(&mut fields)?.contents_of(SEQUENCE)
}

/// The fields of a DER `SubjectPublicKeyInfo`.
pub(super) struct SubjectPublicKeyInfo<'a> {
    /// The contents of the `SubjectPublicKeyInfo`: the encodings of its two fields.
    pub(super) contents: &'a [u8],
    /// The contents of the `algorithm` field.
    pub(super) algorithm: &'a [u8],
    /// The public key: the `subjectPublicKey` field, which has to be a whole number of bytes.
    pub(super) public_key: &'a [u8],
}

impl<'a> SubjectPublicKeyInfo<'a> {
    /// Reads the encoding of a `SubjectPublicKeyInfo`.
    ///
    /// ```ASN.1
    /// SubjectPublicKeyInfo  ::=  SEQUENCE  {
    ///     algorithm            AlgorithmIdentifier,
    ///     subjectPublicKey     BIT STRING  }
    /// ```
    pub(super) fn read(encoding: &'a SubjectPublicKeyInfoDer<'_>) -> Option<Self> {
        let mut outer = encoding.as_ref();
        let contents = Tlv::read(&mut outer)?.contents_of(SEQUENCE)?;
        if !outer.is_empty() {
            return None;
        }

        let mut fields = contents;
        let algorithm = Tlv::read(&mut fields)?.contents_of(SEQUENCE)?;
        let key = Tlv::read(&mut fields)?.contents_of(BIT_STRING)?;
        if !fields.is_empty() {
            return None;
        }

        // The first byte of a BIT STRING counts the bits of its last byte that are unused.
        let (&0, public_key) = key.split_first()? else {
            return None;
        };

        Some(Self {
            contents,
            algorithm,
            public_key,
        })
    }
}

/// One DER encoded value: its tag, and its contents.
struct Tlv<'a> {
    tag: u8,
    contents: &'a [u8],
}

impl<'a> Tlv<'a> {
    /// Takes the encoding of one value from the front of `input`.
    ///
    /// The length has to be written in the fewest bytes, as DER requires. Tags above 30,
    /// which take more than one byte, are refused: no field of a certificate has one.
    fn read(input: &mut &'a [u8]) -> Option<Self> {
        let (&tag, rest) = input.split_first()?;
        if tag & 0x1f == 0x1f {
            return None;
        }

        let (&first, rest) = rest.split_first()?;
        let (len, rest) = match first {
            0x00..=0x7f => (usize::from(first), rest),
            0x81 => {
                let (&len, rest) = rest.split_first()?;
                if len < 0x80 {
                    return None;
                }
                (usize::from(len), rest)
            }
            0x82 => {
                let (len, rest) = rest.split_first_chunk::<2>()?;
                if len[0] == 0 {
                    return None;
                }
                (usize::from(u16::from_be_bytes(*len)), rest)
            }
            0x83 => {
                let (len, rest) = rest.split_first_chunk::<3>()?;
                if len[0] == 0 {
                    return None;
                }
                let len = u32::from_be_bytes([0, len[0], len[1], len[2]]);
                (usize::try_from(len).ok()?, rest)
            }
            // An indefinite length, or one of 16 MiB or more. A TLS certificate is smaller.
            _ => return None,
        };

        let (contents, rest) = rest.split_at_checked(len)?;
        *input = rest;
        Some(Self { tag, contents })
    }

    /// The contents of this value, if its tag is `tag`.
    fn contents_of(&self, tag: u8) -> Option<&'a [u8]> {
        (self.tag == tag).then_some(self.contents)
    }
}

const INTEGER: u8 = 0x02;
const BIT_STRING: u8 = 0x03;
const SEQUENCE: u8 = 0x30;
/// The tag of the `version` field of a `TBSCertificate`: `[0] EXPLICIT`.
const VERSION: u8 = 0xa0;

#[cfg(test)]
mod tests {
    use alloc::vec::Vec;
    use std::vec;

    use super::*;

    #[test]
    fn serial_numbers() {
        let cases: &[(&[u8], Option<u64>)] = &[
            (&[], None),
            (&[0x00], Some(0)),
            (&[0x01], Some(1)),
            (&[0x7f], Some(0x7f)),
            (&[0x00, 0x80], Some(0x80)),
            // Negative.
            (&[0x80], None),
            (&[0xff], None),
            (&[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff], None),
            // Not the shortest encoding.
            (&[0x00, 0x00], None),
            (&[0x00, 0x01], None),
            (&[0x00, 0x7f, 0xff], None),
            (&[0x00, 0x00, 0x80], None),
            // 2^48
            (&[0x01, 0, 0, 0, 0, 0, 0], Some(1 << 48)),
            // 2^63 - 1
            (
                &[0x7f, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff],
                Some(i64::MAX as u64),
            ),
            // 2^63
            (&[0x00, 0x80, 0, 0, 0, 0, 0, 0, 0], Some(1 << 63)),
            // 2^64 - 1
            (
                &[0x00, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff],
                Some(u64::MAX),
            ),
            // 2^64
            (&[0x01, 0, 0, 0, 0, 0, 0, 0, 0], None),
            (&[0x00, 0x80, 0, 0, 0, 0, 0, 0, 0, 0], None),
        ];

        for (contents, expected) in cases {
            assert_eq!(serial_number(contents), *expected, "{contents:?}");
        }
    }

    #[test]
    fn tags() {
        // A tag in one byte, of any class.
        for tag in [0x02, 0x30, 0x1e, 0x7e, 0x80, 0xa0, 0xde] {
            let mut input = &[tag, 0x01, 0xff, 0x00][..];
            let tlv = Tlv::read(&mut input).unwrap();
            assert_eq!(
                (tlv.tag, tlv.contents, input),
                (tag, &[0xff][..], &[0x00][..])
            );
        }

        // A tag number of 31 or more takes further bytes, which no field read here has.
        for tag in [0x1f, 0x3f, 0x5f, 0x7f, 0x9f, 0xbf, 0xdf, 0xff] {
            assert!(Tlv::read(&mut &[tag, 0x01, 0xff, 0x00][..]).is_none());
            assert!(Tlv::read(&mut &[tag, 0x20, 0x01, 0xff][..]).is_none());
        }
    }

    #[test]
    fn lengths() {
        fn read(mut input: &[u8]) -> Option<(usize, usize)> {
            let tlv = Tlv::read(&mut input)?;
            Some((tlv.contents.len(), input.len()))
        }

        fn with_header(header: &[u8], contents: usize) -> Vec<u8> {
            let mut encoding = header.to_vec();
            encoding.resize(header.len() + contents, 0);
            encoding
        }

        assert_eq!(read(&[0x30, 0x00]), Some((0, 0)));
        assert_eq!(read(&[0x30, 0x01, 0xff, 0xee]), Some((1, 1)));
        assert_eq!(read(&with_header(&[0x30, 0x7f], 127)), Some((127, 0)));
        assert_eq!(read(&with_header(&[0x30, 0x81, 0x80], 128)), Some((128, 0)));
        assert_eq!(read(&with_header(&[0x30, 0x81, 0xff], 255)), Some((255, 0)));
        assert_eq!(
            read(&with_header(&[0x30, 0x82, 0x01, 0x00], 256)),
            Some((256, 0))
        );
        assert_eq!(
            read(&with_header(&[0x30, 0x83, 0x01, 0x00, 0x00], 65536)),
            Some((65536, 0))
        );

        // Too short for the length.
        assert_eq!(read(&[]), None);
        assert_eq!(read(&[0x30]), None);
        assert_eq!(read(&[0x30, 0x01]), None);
        assert_eq!(read(&with_header(&[0x30, 0x81, 0x80], 127)), None);
        assert_eq!(read(&[0x30, 0x82, 0x01]), None);

        // Not the fewest length bytes.
        assert_eq!(read(&with_header(&[0x30, 0x81, 0x7f], 127)), None);
        assert_eq!(read(&with_header(&[0x30, 0x82, 0x00, 0x80], 128)), None);
        assert_eq!(
            read(&with_header(&[0x30, 0x83, 0x00, 0x01, 0x00], 256)),
            None
        );

        // An indefinite length, and lengths of four bytes or more.
        assert_eq!(read(&[0x30, 0x80, 0x00, 0x00]), None);
        assert_eq!(read(&[0x30, 0x84, 0x00, 0x00, 0x00, 0x00]), None);
        assert_eq!(read(&[0x30, 0xff]), None);

        // A tag of more than one byte.
        assert_eq!(read(&[0x1f, 0x20, 0x00]), None);
        assert_eq!(read(&[0xbf, 0x20, 0x00]), None);
    }

    #[test]
    fn tbs_certificate_fields() {
        let version = vec![0xa0, 0x03, 0x02, 0x01, 0x02];
        let serial = vec![0x02, 0x01, 0x05];
        let signature = vec![0x30, 0x03, 0x06, 0x01, 0x2a];
        let issuer = vec![0x30, 0x02, 0x31, 0x00];
        let validity = vec![0x30, 0x00];
        let subject = vec![0x30, 0x00];
        let algorithm = vec![0x30, 0x03, 0x06, 0x01, 0x2b];
        let key = vec![0x03, 0x02, 0x00, 0xab];
        let spki = [vec![0x30, 0x09], algorithm.clone(), key].concat();
        let extensions = vec![0xa3, 0x02, 0x30, 0x00];

        let sequence = |fields: &[&[u8]]| {
            let contents = fields.concat();
            [vec![0x30, contents.len() as u8], contents].concat()
        };

        let with_version = sequence(&[
            &version,
            &serial,
            &signature,
            &issuer,
            &validity,
            &subject,
            &spki,
            &extensions,
        ]);
        let tbs = TbsCertificate::read(&with_version).unwrap();
        assert_eq!(tbs.version, version);
        assert_eq!(tbs.serial_number(), Some(5));
        assert_eq!(tbs.signature_algorithm, &signature[2..]);
        assert_eq!(tbs.issuer, &issuer[2..]);
        assert_eq!(
            tbs.issuer_validity_subject,
            [issuer.clone(), validity.clone(), subject.clone()].concat()
        );
        assert_eq!(tbs.subject_public_key_info, spki);
        assert_eq!(tbs.subject_public_key_algorithm, algorithm);
        assert_eq!(tbs.after_subject_public_key_info, extensions);

        let without_version = sequence(&[&serial, &signature, &issuer, &validity, &subject, &spki]);
        let tbs = TbsCertificate::read(&without_version).unwrap();
        assert_eq!(tbs.version, &[] as &[u8]);
        assert_eq!(tbs.serial_number(), Some(5));
        assert_eq!(tbs.after_subject_public_key_info, &[] as &[u8]);

        // Data after the TBSCertificate, a missing field, and every truncation.
        assert!(TbsCertificate::read(&[with_version.clone(), vec![0x00]].concat()).is_none());
        assert!(
            TbsCertificate::read(&sequence(&[
                &serial, &signature, &issuer, &validity, &subject
            ]))
            .is_none()
        );
        for len in 0..with_version.len() {
            assert!(
                TbsCertificate::read(&with_version[..len]).is_none(),
                "{len}"
            );
        }
    }

    #[test]
    fn subject_public_key_info_fields() {
        let encoding = [
            0x30, 0x09, 0x30, 0x03, 0x06, 0x01, 0x2b, 0x03, 0x02, 0x00, 0xab,
        ];
        let der = SubjectPublicKeyInfoDer::from(&encoding[..]);
        let spki = SubjectPublicKeyInfo::read(&der).unwrap();
        assert_eq!(spki.contents, &encoding[2..]);
        assert_eq!(spki.algorithm, &[0x06, 0x01, 0x2b]);
        assert_eq!(spki.public_key, &[0xab]);

        // Unused bits in the key, data after the key, data after the whole.
        for bad in [
            &[
                0x30, 0x09, 0x30, 0x03, 0x06, 0x01, 0x2b, 0x03, 0x02, 0x01, 0xab,
            ][..],
            &[
                0x30, 0x0a, 0x30, 0x03, 0x06, 0x01, 0x2b, 0x03, 0x02, 0x00, 0xab, 0x00,
            ][..],
            &[
                0x30, 0x09, 0x30, 0x03, 0x06, 0x01, 0x2b, 0x03, 0x02, 0x00, 0xab, 0x00,
            ][..],
            &[0x30, 0x07, 0x30, 0x03, 0x06, 0x01, 0x2b, 0x03, 0x00][..],
        ] {
            assert!(SubjectPublicKeyInfo::read(&SubjectPublicKeyInfoDer::from(bad)).is_none());
        }
    }
}
