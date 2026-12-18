//! Merkle Tree Certificates.
//!
//! A Merkle Tree certificate is an X.509 certificate that carries, where its signature
//! would be, a proof that the certification authority recorded the certificate in an
//! append-only _issuance log_. The proof is a few hashes, and the signatures of the log's
//! _cosigners_: the certification authority itself, and other parties that watch the log.
//! A relying party that already knows the hash of a part of the log (a _trusted subtree_)
//! needs no signature at all. This is what makes these certificates practical with
//! post-quantum signature schemes, whose signatures are large.
//!
//! This module implements the relying party of
//! [draft-ietf-plants-merkle-tree-certs-09][draft]: it is what a TLS client needs to accept
//! a server's Merkle Tree certificate. The protocol is still a draft, and this API may change
//! with it.
//!
//! # Trusting a Merkle Tree certification authority
//!
//! Describe each certification authority with a [`MerkleTreeCa`], and give them to
//! [`ServerVerifierBuilder::with_merkle_tree_cas()`]:
//!
//! ```
//! # use rustls::RootCertStore;
//! # use rustls::client::WebPkiServerVerifier;
//! # use rustls::crypto::CryptoProvider;
//! # use rustls::mtc::{Cosigner, CosignerPolicy, MerkleTreeCa, MerkleTreeConfigError};
//! # use rustls::pki_types::{SignatureVerificationAlgorithm, SubjectPublicKeyInfoDer};
//! # fn example(
//! #     provider: &CryptoProvider,
//! #     ml_dsa_44: &'static dyn SignatureVerificationAlgorithm,
//! #     ca_key: SubjectPublicKeyInfoDer<'_>,
//! #     witness_keys: [SubjectPublicKeyInfoDer<'_>; 2],
//! # ) -> Result<(), Box<dyn core::error::Error>> {
//! let [first_key, second_key] = witness_keys;
//!
//! // The certification authority signs its log with its cosigner key. Its ID as a cosigner
//! // is its ID as a certification authority.
//! let ca_cosigner = Cosigner::new("32473.1".parse()?, ml_dsa_44, ca_key)?;
//!
//! // Also require one of two witnesses to have signed the same view of the log.
//! let witnesses = [
//!     Cosigner::new("32473.2.1".parse()?, ml_dsa_44, first_key)?,
//!     Cosigner::new("32473.2.2".parse()?, ml_dsa_44, second_key)?,
//! ];
//!
//! let ca = MerkleTreeCa::new(ca_cosigner, CosignerPolicy::quorum(witnesses, 1)?)?
//!     // Entries 0 to 999 of log 1 have expired, or should not be trusted.
//!     .with_revoked_serial_numbers([(1 << 48)..=(1 << 48) + 999])?;
//!
//! let verifier = WebPkiServerVerifier::builder(RootCertStore::empty().into(), provider)
//!     .with_merkle_tree_cas([ca])
//!     .build()?;
//! # Ok(())
//! # }
//! ```
//!
//! The verifier goes on accepting certificates that chain to its [`RootCertStore`]. A
//! certificate is checked as a Merkle Tree certificate exactly when its signature algorithm
//! is `id-alg-mtcProof`, and only then against the Merkle Tree certification authorities.
//! A cosigner key is never used to check a signature made directly on a certificate.
//!
//! # What is checked
//!
//! For a Merkle Tree certificate, the verifier carries out Section 7.2 of the draft:
//!
//! - the certificate's serial number names an entry of one of the authority's logs, and is
//!   not in a revoked range;
//! - the inclusion proof shows that the entry for this certificate is in the subtree that
//!   the proof names;
//! - that subtree is either one of the authority's [`TrustedSubtree`]s, or signed by the
//!   authority's cosigner and by as many other cosigners as its [`CosignerPolicy`] asks for.
//!
//! Everything else is checked as for any other certificate: its validity period, its key
//! usage, the name of the server, and any certificate revocation lists the verifier has.
//! A list for a Merkle Tree certification authority is one signed with its cosigner key.
//!
//! # What is not supported
//!
//! - Certification authorities under a Merkle Tree certification authority. Only
//!   certificates that the authority issued itself are accepted, so what is accepted is
//!   always in its log.
//! - Client certificates.
//! - Telling the server which authorities and trusted subtrees the client has, with the TLS
//!   `trust_anchors` extension. A server has to know what to send by other means.
//! - Checking that a subtree is consistent with a log before trusting it, and fetching
//!   trusted subtrees. The application supplies subtrees it has reason to trust.
//! - Reading the configuration of an authority from a certificate (Section 5.5).
//! - Hash functions other than SHA-256, the only one the draft defines. The crypto provider
//!   has to have a cipher suite that uses SHA-256.
//! - Certificates of more than 65,538 bytes: no certificate may be longer. A proof may have
//!   more signatures than that leaves room for, about fourteen of ML-DSA-87, and such a
//!   certificate is refused as badly encoded.
//!
//! [draft]: https://datatracker.ietf.org/doc/draft-ietf-plants-merkle-tree-certs/09/
//! [`ServerVerifierBuilder::with_merkle_tree_cas()`]: crate::client::ServerVerifierBuilder::with_merkle_tree_cas
//! [`RootCertStore`]: crate::RootCertStore

use alloc::vec::Vec;
use core::fmt;
use core::hash::{Hash, Hasher};
use core::ops::RangeInclusive;

use pki_types::{
    CertificateDer, Der, SignatureVerificationAlgorithm, SubjectPublicKeyInfoDer, TrustAnchor,
    UnixTime,
};
use webpki::{ExtendedKeyUsage, PathBuilder, RevocationOptions};

use self::der::SubjectPublicKeyInfo;
use self::tree::Subtree;
use self::verify::{MTC_PROOF_ALGORITHM, ProofVerifier};
use super::verify::ParsedCertificate;
use super::{VerifierBuilderError, pki_error};
use crate::crypto::{CryptoProvider, HashAlgorithm, hash};
use crate::error::{CertificateError, Error};

mod der;
mod id;
mod index;
mod proof;
mod tree;
mod verify;

pub use id::TrustAnchorId;

/// A Merkle Tree certification authority, as a relying party is configured to trust it.
///
/// This is the configuration of Section 7.1 of the draft. See the [module documentation]
/// for an example.
///
/// [module documentation]: self
#[derive(Clone, Debug, Hash)]
pub struct MerkleTreeCa {
    /// The cosigner that the certification authority runs. Its ID is the authority's ID.
    cosigner: Cosigner,
    /// The authority's distinguished name: the contents of a DER `Name`.
    name: Vec<u8>,
    policy: CosignerPolicy,
    /// The serial numbers that the authority may use.
    serials: RangeInclusive<u64>,
    revoked: Vec<RangeInclusive<u64>>,
    trusted_subtrees: Vec<TrustedSubtree>,
}

impl MerkleTreeCa {
    /// Describes the certification authority that signs its issuance logs as `cosigner`.
    ///
    /// The ID of the authority is the ID of `cosigner`. A subtree of one of its logs is
    /// accepted once `cosigner` and the cosigners that `policy` asks for have signed it.
    ///
    /// `policy` cannot name `cosigner` again.
    pub fn new(cosigner: Cosigner, policy: CosignerPolicy) -> Result<Self, MerkleTreeConfigError> {
        if policy
            .cosigners
            .iter()
            .any(|other| other.id == cosigner.id)
        {
            return Err(MerkleTreeConfigError::DuplicateCosigner);
        }

        Ok(Self {
            name: cosigner.id.distinguished_name(),
            cosigner,
            policy,
            serials: MIN_SERIAL..=u64::MAX,
            revoked: Vec::new(),
            trusted_subtrees: Vec::new(),
        })
    }

    /// The ID of this certification authority.
    pub fn id(&self) -> &TrustAnchorId {
        &self.cosigner.id
    }

    /// Accepts only certificates whose serial number is in `serials`.
    ///
    /// This is the `minSerial` and `maxSerial` of the authority's own description
    /// (Section 5.5 of the draft). By default every serial number that a Merkle Tree
    /// certificate can have is accepted: 2<sup>48</sup> to 2<sup>64</sup>-1.
    ///
    /// The serial number of a Merkle Tree certificate is `(log_number << 48) | index`, where
    /// `index` is the position of its entry in the log. To stop accepting old entries of log
    /// 1, raise the start of the range; to stop accepting logs after log 3, lower its end to
    /// `(4 << 48) - 1`.
    ///
    /// Calling this again replaces the range.
    pub fn with_serial_numbers(
        mut self,
        serials: RangeInclusive<u64>,
    ) -> Result<Self, MerkleTreeConfigError> {
        if *serials.start() < MIN_SERIAL || serials.is_empty() {
            return Err(MerkleTreeConfigError::InvalidSerialRange);
        }

        self.serials = serials;
        Ok(self)
    }

    /// Revokes the certificates whose serial numbers are in any of `ranges`
    /// (Section 7.5 of the draft).
    ///
    /// Calling this again adds to the ranges already revoked. A range that is empty, and so
    /// would revoke nothing, is refused.
    pub fn with_revoked_serial_numbers(
        mut self,
        ranges: impl IntoIterator<Item = RangeInclusive<u64>>,
    ) -> Result<Self, MerkleTreeConfigError> {
        for range in ranges {
            if range.is_empty() {
                return Err(MerkleTreeConfigError::InvalidSerialRange);
            }

            self.revoked.push(range);
        }

        Ok(self)
    }

    /// Accepts certificates whose proof ends at one of `subtrees`, without any signature
    /// (Section 7.4 of the draft).
    ///
    /// A server sends such a certificate, called landmark-relative, to clients that it knows
    /// to have the subtree. It is much smaller than one that carries signatures.
    ///
    /// Only trust a subtree that is known to be consistent with what the cosigners of the
    /// authority's [`CosignerPolicy`] have signed: no signature is checked for it again.
    ///
    /// Calling this again adds to the subtrees already trusted. Two subtrees for the same
    /// part of a log cannot have different hashes.
    pub fn with_trusted_subtrees(
        mut self,
        subtrees: impl IntoIterator<Item = TrustedSubtree>,
    ) -> Result<Self, MerkleTreeConfigError> {
        for subtree in subtrees {
            let existing = self
                .trusted_subtrees
                .iter()
                .find(|existing| existing.is_same_part_as(&subtree));

            match existing {
                Some(existing) if existing.hash != subtree.hash => {
                    return Err(MerkleTreeConfigError::ConflictingTrustedSubtrees);
                }
                Some(_) => {}
                None => self.trusted_subtrees.push(subtree),
            }
        }

        Ok(self)
    }

    /// This authority as a trust anchor for building a certification path.
    fn trust_anchor(&self) -> TrustAnchor<'_> {
        TrustAnchor {
            subject: Der::from_slice(&self.name),
            subject_public_key_info: Der::from_slice(&self.cosigner.public_key_info),
            name_constraints: None,
        }
    }
}

/// A party that signs subtrees of issuance logs.
///
/// Every certification authority runs a cosigner for its own logs. Other cosigners, such as
/// witnesses and mirrors, sign a subtree to state that it is part of the one log they have
/// seen, which keeps an authority from showing different logs to different parties.
#[derive(Clone, Debug)]
pub struct Cosigner {
    id: TrustAnchorId,
    algorithm: &'static dyn SignatureVerificationAlgorithm,
    /// The contents of the cosigner's DER `SubjectPublicKeyInfo`. The public key is at
    /// its end.
    public_key_info: Vec<u8>,
    public_key_len: usize,
}

impl Cosigner {
    /// Describes the cosigner `id`, whose signatures are checked with `algorithm` and
    /// `public_key`.
    ///
    /// `algorithm` comes from the crypto provider. It decides the whole signature scheme,
    /// including any hash function, and has to be one for the kind of key that `public_key`
    /// is.
    pub fn new(
        id: TrustAnchorId,
        algorithm: &'static dyn SignatureVerificationAlgorithm,
        public_key: SubjectPublicKeyInfoDer<'_>,
    ) -> Result<Self, MerkleTreeConfigError> {
        let parsed = SubjectPublicKeyInfo::read(&public_key)
            .ok_or(MerkleTreeConfigError::InvalidPublicKey)?;
        if parsed.algorithm != algorithm.public_key_alg_id().as_ref() {
            return Err(MerkleTreeConfigError::PublicKeyAlgorithmMismatch);
        }

        Ok(Self {
            id,
            algorithm,
            public_key_info: parsed.contents.to_vec(),
            public_key_len: parsed.public_key.len(),
        })
    }

    /// The ID of this cosigner.
    pub fn id(&self) -> &TrustAnchorId {
        &self.id
    }

    fn public_key(&self) -> &[u8] {
        // `new()` took the key from the end of `public_key_info`.
        let start = self.public_key_info.len() - self.public_key_len;
        &self.public_key_info[start..]
    }
}

impl Hash for Cosigner {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let Self {
            id,
            algorithm,
            public_key_info,
            public_key_len,
        } = self;

        id.hash(state);
        algorithm
            .public_key_alg_id()
            .as_ref()
            .hash(state);
        algorithm
            .signature_alg_id()
            .as_ref()
            .hash(state);
        public_key_info.hash(state);
        public_key_len.hash(state);
    }
}

/// Which cosigners, besides the certification authority's own, have to sign a subtree of
/// an issuance log before a certificate in it is accepted.
///
/// The signature of the certification authority's cosigner is always required: it is what
/// shows that the authority issued the certificate. The other cosigners are what makes
/// issuance transparent (Section 7.3 of the draft).
#[derive(Clone, Debug, Hash)]
pub struct CosignerPolicy {
    cosigners: Vec<Cosigner>,
    required: usize,
}

impl CosignerPolicy {
    /// Requires only the signature of the certification authority's own cosigner.
    ///
    /// With this policy nothing stops a certification authority from issuing a certificate
    /// that only its recipient ever sees, as with certificates that are signed directly.
    /// The signatures of other cosigners in a certificate are ignored.
    pub fn ca_only() -> Self {
        Self {
            cosigners: Vec::new(),
            required: 0,
        }
    }

    /// Requires the signatures of the certification authority's own cosigner and of at
    /// least `required` of `cosigners`.
    ///
    /// `required` is at least one and at most the number of `cosigners`, and no two of
    /// `cosigners` have the same ID.
    pub fn quorum(
        cosigners: impl IntoIterator<Item = Cosigner>,
        required: usize,
    ) -> Result<Self, MerkleTreeConfigError> {
        let cosigners = cosigners
            .into_iter()
            .collect::<Vec<_>>();
        if required == 0 || required > cosigners.len() {
            return Err(MerkleTreeConfigError::InvalidQuorum);
        }

        for (i, cosigner) in cosigners.iter().enumerate() {
            if cosigners[..i]
                .iter()
                .any(|earlier| earlier.id == cosigner.id)
            {
                return Err(MerkleTreeConfigError::DuplicateCosigner);
            }
        }

        Ok(Self {
            cosigners,
            required,
        })
    }
}

/// A part of an issuance log whose hash the relying party already trusts.
///
/// See [`MerkleTreeCa::with_trusted_subtrees()`].
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct TrustedSubtree {
    log_number: u16,
    subtree: Subtree,
    hash: Vec<u8>,
}

impl TrustedSubtree {
    /// Describes the entries `start` up to, but not including, `end` of the issuance log
    /// `log_number`, which together have the Merkle Tree hash `hash`.
    ///
    /// Not every range of entries is a subtree: `start` has to be a multiple of the smallest
    /// power of two that is no less than `end - start` (Section 4.1 of the draft). The range
    /// cannot be empty, log numbers start at one, a log has fewer than 2<sup>48</sup>
    /// entries, and `hash` is a SHA-256 hash.
    pub fn new(
        log_number: u16,
        start: u64,
        end: u64,
        hash: &[u8],
    ) -> Result<Self, MerkleTreeConfigError> {
        let subtree = Subtree::new(start, end)
            .filter(|_| start < end && end <= MAX_LOG_SIZE)
            .filter(|_| log_number != 0)
            .filter(|_| hash.len() == LOG_HASH_LEN)
            .ok_or(MerkleTreeConfigError::InvalidTrustedSubtree)?;

        Ok(Self {
            log_number,
            subtree,
            hash: hash.to_vec(),
        })
    }

    fn is_same_part_as(&self, other: &Self) -> bool {
        self.log_number == other.log_number && self.subtree == other.subtree
    }
}

/// Why a part of the configuration for Merkle Tree Certificates was refused.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MerkleTreeConfigError {
    /// Two trusted subtrees for the same part of a log have different hashes.
    ConflictingTrustedSubtrees,
    /// Two cosigners have the same ID.
    DuplicateCosigner,
    /// The public key is not a DER `SubjectPublicKeyInfo`.
    InvalidPublicKey,
    /// The number of cosigners to require is zero, or more than there are cosigners.
    InvalidQuorum,
    /// The range of serial numbers is empty, or starts below 2<sup>48</sup>.
    InvalidSerialRange,
    /// The trust anchor ID is not a relative object identifier of at most 32 bytes, or has a
    /// component of 2<sup>64</sup> or more.
    InvalidTrustAnchorId,
    /// The trusted subtree is not a subtree that an issuance log can have, or its hash has
    /// the wrong length.
    InvalidTrustedSubtree,
    /// The signature verification algorithm is not one for the kind of key that the public
    /// key is.
    PublicKeyAlgorithmMismatch,
}

impl fmt::Display for MerkleTreeConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::ConflictingTrustedSubtrees => {
                "two trusted subtrees for the same part of a log have different hashes"
            }
            Self::DuplicateCosigner => "two cosigners have the same ID",
            Self::InvalidPublicKey => "the public key is not a DER SubjectPublicKeyInfo",
            Self::InvalidQuorum => {
                "the number of cosigners to require is zero, or more than there are cosigners"
            }
            Self::InvalidSerialRange => {
                "the range of serial numbers is empty, or starts below 2^48"
            }
            Self::InvalidTrustAnchorId => "the trust anchor ID is not valid, or not supported",
            Self::InvalidTrustedSubtree => {
                "the trusted subtree is not one an issuance log can have, or its hash has the \
                 wrong length"
            }
            Self::PublicKeyAlgorithmMismatch => {
                "the signature verification algorithm is not one for this kind of public key"
            }
        })
    }
}

impl core::error::Error for MerkleTreeConfigError {}

/// The Merkle Tree certification authorities that a verifier trusts.
#[derive(Debug, Hash)]
pub(crate) struct MerkleTreeCas {
    /// No two have the same ID.
    cas: Vec<MerkleTreeCa>,
    hash: LogHash,
}

impl MerkleTreeCas {
    /// Checks the certification authorities that a verifier was given.
    ///
    /// Returns `None` if it was given none. `hash` is the crypto provider's hash function for
    /// issuance logs, if it has one.
    pub(crate) fn new(
        cas: Vec<MerkleTreeCa>,
        hash: Option<LogHash>,
    ) -> Result<Option<Self>, VerifierBuilderError> {
        if cas.is_empty() {
            return Ok(None);
        }

        for (i, ca) in cas.iter().enumerate() {
            if cas[..i]
                .iter()
                .any(|earlier| earlier.id() == ca.id())
            {
                return Err(VerifierBuilderError::DuplicateMerkleTreeCa);
            }
        }

        match hash {
            Some(hash) => Ok(Some(Self { cas, hash })),
            None => Err(VerifierBuilderError::MerkleTreeHashUnavailable),
        }
    }

    /// Verifies a Merkle Tree certificate as a server's certificate.
    ///
    /// The certificate has to be issued by one of these certification authorities and valid
    /// at `now`. This returns when it expires.
    ///
    /// `signature_algorithms` are the algorithms that may check the signature of a certificate
    /// revocation list.
    pub(crate) fn verify_server_certificate(
        &self,
        certificate: &ParsedCertificate<'_>,
        revocation: Option<RevocationOptions<'_>>,
        now: UnixTime,
        signature_algorithms: &[&dyn SignatureVerificationAlgorithm],
    ) -> Result<UnixTime, Error> {
        let ca = self
            .cas
            .iter()
            .find(|ca| ca.name == certificate.0.issuer())
            .ok_or(CertificateError::UnknownIssuer)?;

        // The path builder reports whatever a proof is refused for as a bad signature.
        // Report a serial number that is revoked as what it is.
        if der::serial_number(certificate.0.serial()).is_some_and(|serial| ca.is_revoked(serial)) {
            return Err(CertificateError::Revoked.into());
        }

        // The path builder picks an algorithm by the signature algorithm of what it checks.
        // The certificate's is `id-alg-mtcProof`, which only `proof_verifier` answers to,
        // and with no intermediate certificates there is no other certificate to check. The
        // other algorithms are there for certificate revocation lists, which a Merkle Tree
        // certification authority signs directly with its cosigner key (Section 5.4).
        let proof_verifier = ProofVerifier {
            ca,
            hash: self.hash,
        };
        let mut algorithms: Vec<&dyn SignatureVerificationAlgorithm> = Vec::new();
        algorithms.push(&proof_verifier);
        if revocation.is_some() {
            algorithms.extend(signature_algorithms);
        }

        let anchor = ca.trust_anchor();
        PathBuilder::new(
            &[],
            revocation,
            &ExtendedKeyUsage::SERVER_AUTH,
            &algorithms,
            core::slice::from_ref(&anchor),
        )
        .build(&certificate.0, now)
        .map(|path| path.not_after())
        .map_err(pki_error)
    }
}

/// Whether `certificate` is a Merkle Tree certificate: one whose signature algorithm is
/// `id-alg-mtcProof`.
///
/// Such a certificate has a proof where its signature would be, which only a Merkle Tree
/// certification authority's configuration can check.
pub(crate) fn is_merkle_tree_certificate(certificate: &CertificateDer<'_>) -> bool {
    der::signature_algorithm(certificate) == Some(MTC_PROOF_ALGORITHM)
}

/// The hash function of an issuance log, from a crypto provider.
#[derive(Clone, Copy)]
pub(crate) struct LogHash(&'static dyn hash::Hash);

impl LogHash {
    /// The provider's SHA-256, if any of its cipher suites uses it.
    pub(crate) fn from_provider(provider: &CryptoProvider) -> Option<Self> {
        let tls13 = provider
            .tls13_cipher_suites
            .iter()
            .map(|suite| suite.common.hash_provider);
        let tls12 = provider
            .tls12_cipher_suites
            .iter()
            .map(|suite| suite.common.hash_provider);

        tls13
            .chain(tls12)
            .find(|hash| {
                hash.algorithm() == HashAlgorithm::SHA256 && hash.output_len() == LOG_HASH_LEN
            })
            .map(Self)
    }
}

impl fmt::Debug for LogHash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("LogHash")
            .field(&self.0.algorithm())
            .finish()
    }
}

impl Hash for LogHash {
    fn hash<H: Hasher>(&self, state: &mut H) {
        u8::from(self.0.algorithm()).hash(state);
    }
}

/// The length of a SHA-256 hash.
const LOG_HASH_LEN: usize = 32;

/// The most entries an issuance log can have: 2<sup>48</sup>-1 (Section 5.2 of the draft).
const MAX_LOG_SIZE: u64 = (1 << 48) - 1;

/// The smallest serial number of a Merkle Tree certificate: entry 0 of log 1.
const MIN_SERIAL: u64 = 1 << 48;

#[cfg(test)]
mod tests;
