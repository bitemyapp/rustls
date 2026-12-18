use alloc::vec::Vec;
use core::fmt;
use core::str::FromStr;

use super::MerkleTreeConfigError;

/// A trust anchor identifier, as defined in [draft-ietf-tls-trust-anchor-ids].
///
/// Merkle Tree certification authorities and the cosigners of their issuance logs are named
/// by trust anchor IDs. A trust anchor ID is an object identifier under the arc
/// `1.3.6.1.4.1`, written relative to that arc: the ID `32473.1` stands for the object
/// identifier `1.3.6.1.4.1.32473.1`.
///
/// `TrustAnchorId` parses from and prints as that dotted decimal form:
///
/// ```
/// # use rustls::mtc::TrustAnchorId;
/// let id = "32473.1".parse::<TrustAnchorId>().unwrap();
/// assert_eq!(id.as_bytes(), &[0x81, 0xfd, 0x59, 0x01]);
/// assert_eq!(id.to_string(), "32473.1");
/// ```
///
/// rustls supports IDs whose components are each less than 2<sup>64</sup>.
///
/// [draft-ietf-tls-trust-anchor-ids]: https://datatracker.ietf.org/doc/draft-ietf-tls-trust-anchor-ids/
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct TrustAnchorId(Vec<u8>);

impl TrustAnchorId {
    /// Reads a trust anchor ID from its binary representation.
    ///
    /// The binary representation is the contents octets of the DER encoding of the relative
    /// object identifier. It is at most 32 bytes long.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, MerkleTreeConfigError> {
        if bytes.is_empty() || bytes.len() > Self::MAX_LEN {
            return Err(MerkleTreeConfigError::InvalidTrustAnchorId);
        }

        for component in Components::new(bytes) {
            component?;
        }

        Ok(Self(bytes.to_vec()))
    }

    /// The binary representation of this ID.
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }

    /// The distinguished name of the certification authority with this ID, as the contents of
    /// a DER `Name`.
    ///
    /// The name has one attribute, of type `id-rdna-trustAnchorID`, whose value is this ID as
    /// a `RELATIVE-OID`.
    pub(super) fn distinguished_name(&self) -> Vec<u8> {
        // `from_bytes()` and `from_str()` limit the ID to `MAX_LEN` bytes, so every length
        // here is below 128 and takes one byte.
        let id_len = self.0.len();
        let attribute_len = ID_RDNA_TRUST_ANCHOR_ID.len() + 2 + id_len;

        let mut name = Vec::with_capacity(4 + attribute_len);
        name.extend([DER_SET, (2 + attribute_len) as u8]);
        name.extend([DER_SEQUENCE, attribute_len as u8]);
        name.extend(ID_RDNA_TRUST_ANCHOR_ID);
        name.extend([DER_RELATIVE_OID, id_len as u8]);
        name.extend(&self.0);
        name
    }

    /// The name of this ID in a signed subtree: `oid/`, followed by the whole object
    /// identifier in dotted decimal.
    pub(super) fn signed_name(&self) -> Vec<u8> {
        use alloc::string::ToString;

        let mut name = SIGNED_NAME_PREFIX.to_vec();
        name.extend(self.to_string().as_bytes());
        name
    }

    fn components(&self) -> impl Iterator<Item = u64> + '_ {
        // The constructors checked that every component decodes.
        Components::new(&self.0).map_while(Result::ok)
    }

    /// The longest binary representation of a trust anchor ID.
    const MAX_LEN: usize = 32;
}

impl FromStr for TrustAnchorId {
    type Err = MerkleTreeConfigError;

    /// Reads a trust anchor ID from its dotted decimal form, such as `32473.1`.
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let mut bytes = Vec::new();
        for component in s.split('.') {
            let digits = component.as_bytes();
            let canonical = match digits {
                [] => false,
                [b'0'] => true,
                [b'0', ..] => false,
                _ => digits.iter().all(u8::is_ascii_digit),
            };

            if !canonical {
                return Err(MerkleTreeConfigError::InvalidTrustAnchorId);
            }

            let value = component
                .parse::<u64>()
                .map_err(|_| MerkleTreeConfigError::InvalidTrustAnchorId)?;
            push_component(value, &mut bytes);
        }

        match bytes.len() <= Self::MAX_LEN {
            true => Ok(Self(bytes)),
            false => Err(MerkleTreeConfigError::InvalidTrustAnchorId),
        }
    }
}

impl fmt::Display for TrustAnchorId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, component) in self.components().enumerate() {
            if i != 0 {
                f.write_str(".")?;
            }
            write!(f, "{component}")?;
        }
        Ok(())
    }
}

impl fmt::Debug for TrustAnchorId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "TrustAnchorId({self})")
    }
}

/// The components of a relative object identifier, read from its contents octets.
///
/// Each component is a base 128 number, most significant digit first, in the fewest digits.
/// Every digit but the last has its top bit set.
struct Components<'a> {
    bytes: &'a [u8],
}

impl<'a> Components<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes }
    }
}

impl Iterator for Components<'_> {
    type Item = Result<u64, MerkleTreeConfigError>;

    fn next(&mut self) -> Option<Self::Item> {
        let (&first, _) = self.bytes.split_first()?;
        if first == 0x80 {
            // A leading zero digit: the component is not in the fewest digits.
            self.bytes = &[];
            return Some(Err(MerkleTreeConfigError::InvalidTrustAnchorId));
        }

        let mut value = 0u64;
        while let Some((&byte, rest)) = self.bytes.split_first() {
            self.bytes = rest;
            if value >> (u64::BITS - 7) != 0 {
                break;
            }

            value = (value << 7) | u64::from(byte & 0x7f);
            if byte & 0x80 == 0 {
                return Some(Ok(value));
            }
        }

        // The component does not fit in 64 bits, or its last digit is missing.
        self.bytes = &[];
        Some(Err(MerkleTreeConfigError::InvalidTrustAnchorId))
    }
}

/// Appends `value` to `out` as a component of a relative object identifier.
fn push_component(value: u64, out: &mut Vec<u8>) {
    let digits = (u64::BITS - value.leading_zeros())
        .div_ceil(7)
        .max(1);
    for digit in (0..digits).rev() {
        let more = match digit {
            0 => 0x00,
            _ => 0x80,
        };
        out.push(((value >> (7 * digit)) & 0x7f) as u8 | more);
    }
}

/// The DER encoding of the attribute type `id-rdna-trustAnchorID`, `1.3.6.1.5.5.7.25.3`.
const ID_RDNA_TRUST_ANCHOR_ID: &[u8] =
    &[0x06, 0x08, 0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x19, 0x03];

/// What precedes the dotted decimal form of a trust anchor ID in a signed subtree.
const SIGNED_NAME_PREFIX: &[u8] = b"oid/1.3.6.1.4.1.";

const DER_RELATIVE_OID: u8 = 0x0d;
const DER_SEQUENCE: u8 = 0x30;
const DER_SET: u8 = 0x31;

#[cfg(test)]
mod tests {
    use alloc::string::ToString;
    use std::vec;

    use super::*;

    /// The example of draft-ietf-tls-trust-anchor-ids, Sections 4 and 4.1.
    #[test]
    fn draft_example() {
        let id = "32473.1"
            .parse::<TrustAnchorId>()
            .unwrap();
        assert_eq!(id.as_bytes(), &[0x81, 0xfd, 0x59, 0x01]);
        assert_eq!(
            id,
            TrustAnchorId::from_bytes(&[0x81, 0xfd, 0x59, 0x01]).unwrap()
        );
        assert_eq!(id.to_string(), "32473.1");
        assert_eq!(std::format!("{id:?}"), "TrustAnchorId(32473.1)");

        // `1.3.6.1.5.5.7.25.3=#0d0481fd5901`
        assert_eq!(
            id.distinguished_name(),
            vec![
                0x31, 0x12, 0x30, 0x10, 0x06, 0x08, 0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x19, 0x03,
                0x0d, 0x04, 0x81, 0xfd, 0x59, 0x01
            ]
        );

        // draft-ietf-plants-merkle-tree-certs-09, Section 5.3.1
        assert_eq!(id.signed_name(), b"oid/1.3.6.1.4.1.32473.1");
    }

    #[test]
    fn dotted_decimal_round_trips() {
        for text in [
            "0",
            "1",
            "127",
            "128",
            "16383.16384",
            "32473.1.0.65535",
            "18446744073709551615",
            "0.0.0",
        ] {
            let id = text.parse::<TrustAnchorId>().unwrap();
            assert_eq!(id.to_string(), text);
            assert_eq!(TrustAnchorId::from_bytes(id.as_bytes()).unwrap(), id);
        }
    }

    #[test]
    fn rejects_bad_dotted_decimal() {
        for text in [
            "",
            ".",
            "1.",
            ".1",
            "1..2",
            "01",
            "1.00",
            "+1",
            "-1",
            "1 ",
            "a",
            "1.2a",
            // 2^64
            "18446744073709551616",
            // 33 bytes
            "1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1",
        ] {
            assert_eq!(
                text.parse::<TrustAnchorId>(),
                Err(MerkleTreeConfigError::InvalidTrustAnchorId),
                "{text:?}"
            );
        }

        // 32 bytes
        "1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1"
            .parse::<TrustAnchorId>()
            .unwrap();
    }

    #[test]
    fn rejects_bad_bytes() {
        let too_big = [0x82, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00];
        let cases: &[&[u8]] = &[
            // empty
            &[],
            // the last digit of the component is missing
            &[0x81],
            &[0x01, 0x81],
            // a leading zero digit
            &[0x80, 0x01],
            &[0x01, 0x80, 0x01],
            // 2^64
            &too_big,
            // 33 bytes
            &[1; 33],
        ];

        for bytes in cases {
            assert_eq!(
                TrustAnchorId::from_bytes(bytes),
                Err(MerkleTreeConfigError::InvalidTrustAnchorId),
                "{bytes:?}"
            );
        }

        // 2^64 - 1
        let largest = [0x81, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f];
        assert_eq!(
            TrustAnchorId::from_bytes(&largest)
                .unwrap()
                .to_string(),
            "18446744073709551615"
        );
        TrustAnchorId::from_bytes(&[1; 32]).unwrap();
    }
}
