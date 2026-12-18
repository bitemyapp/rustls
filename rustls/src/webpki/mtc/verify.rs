//! Verifying the proof that a Merkle Tree certificate carries (Section 7.2).
//!
//! Section numbers refer to draft-ietf-plants-merkle-tree-certs-09.

use alloc::format;
use alloc::vec::Vec;

use pki_types::{AlgorithmIdentifier, InvalidSignature, SignatureVerificationAlgorithm};

use super::der::TbsCertificate;
use super::id::TrustAnchorId;
use super::proof::Proof;
use super::tree::{LEAF_PREFIX, Subtree};
use super::{Cosigner, LogHash, MerkleTreeCa, index};
use crate::crypto::hash::{Hash, Output};

impl MerkleTreeCa {
    /// Decides whether `proof` shows that this certification authority issued the
    /// certificate whose `TBSCertificate` is encoded as `tbs_certificate`.
    ///
    /// This is the procedure of Section 7.2, which takes the place of checking the signature
    /// of a certificate. The steps it is numbered by are the steps of that procedure.
    pub(super) fn verify_proof(
        &self,
        hash: &dyn Hash,
        tbs_certificate: &[u8],
        proof: &[u8],
    ) -> Result<(), Rejected> {
        // Step 1.
        let tbs = TbsCertificate::read(tbs_certificate).ok_or(Rejected::Certificate)?;
        if tbs.signature_algorithm != MTC_PROOF_ALGORITHM {
            return Err(Rejected::SignatureAlgorithm);
        }

        // Step 2.
        let proof = Proof::read(proof)?;

        // Steps 3 and 4.
        let serial = tbs
            .serial_number()
            .ok_or(Rejected::SerialNumber)?;
        if self.is_revoked(serial) {
            return Err(Rejected::Revoked);
        }

        // Step 5.
        let index = index::entry_index(serial);
        let log_number = index::log_number(serial);
        if log_number == 0 {
            return Err(Rejected::LogNumber);
        }

        // Step 6. The log is one of this authority's only if the certificate names this
        // authority as its issuer.
        if tbs.issuer != self.name.as_slice() {
            return Err(Rejected::Issuer);
        }

        // Steps 7 to 9.
        let entry_hash = entry_hash(hash, &tbs, proof.extensions).ok_or(Rejected::Certificate)?;

        // Step 10.
        let subtree = Subtree::new(proof.start, proof.end).ok_or(Rejected::InclusionProof)?;
        let subtree_hash = subtree
            .evaluate_inclusion_proof(hash, index, entry_hash, proof.inclusion_proof)
            .ok_or(Rejected::InclusionProof)?;

        // Step 11.
        if let Some(trusted) = self.trusted_subtree_hash(log_number, subtree) {
            return match trusted == subtree_hash.as_ref() {
                true => Ok(()),
                false => Err(Rejected::TrustedSubtree),
            };
        }

        // Step 12.
        let signed = SignedSubtree {
            log_origin: self.log_origin(log_number),
            subtree,
            hash: subtree_hash,
        };

        let ca_id = self.cosigner.id.as_bytes();
        let by_ca = proof
            .cosignatures()
            .find(|cosignature| cosignature.cosigner_id == ca_id)
            .ok_or(Rejected::CaCosignature)?;
        if !signed.is_signed_by(&self.cosigner, by_ca.signature) {
            return Err(Rejected::CaCosignature);
        }

        // No two cosignatures of a proof are from one cosigner, and no two cosigners of a
        // policy have the same ID, so no cosigner is counted twice.
        let mut missing = self.policy.required;
        for cosignature in proof.cosignatures() {
            if missing == 0 {
                break;
            }

            let cosigner = self
                .policy
                .cosigners
                .iter()
                .find(|cosigner| cosigner.id.as_bytes() == cosignature.cosigner_id);
            if cosigner.is_some_and(|cosigner| signed.is_signed_by(cosigner, cosignature.signature))
            {
                missing -= 1;
            }
        }

        match missing {
            0 => Ok(()),
            _ => Err(Rejected::Quorum),
        }
    }

    /// Whether this authority's configuration revokes the certificate with this serial number
    /// (Section 7.5).
    pub(super) fn is_revoked(&self, serial: u64) -> bool {
        !self.serials.contains(&serial)
            || self
                .revoked
                .iter()
                .any(|range| range.contains(&serial))
    }

    /// The name, in a signed subtree, of the issuance log with this number (Section 5.3.1).
    ///
    /// The ID of a log is the ID of its authority, followed by the components 0 and the log
    /// number (Section 5.2).
    fn log_origin(&self, log_number: u16) -> Vec<u8> {
        let mut origin = self.cosigner.id.signed_name();
        origin.extend(format!(".0.{log_number}").as_bytes());
        origin
    }

    fn trusted_subtree_hash(&self, log_number: u16, subtree: Subtree) -> Option<&[u8]> {
        self.trusted_subtrees
            .iter()
            .find(|trusted| trusted.log_number == log_number && trusted.subtree == subtree)
            .map(|trusted| trusted.hash.as_slice())
    }
}

/// Why a Merkle Tree certificate's proof was not accepted.
///
/// Callers see every one of these as a bad signature, except for revocation. Tests tell
/// them apart.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Rejected {
    /// The certification authority's cosigner did not sign the subtree.
    CaCosignature,
    /// The `TBSCertificate` is not DER, or its public key cannot be hashed into a log entry.
    Certificate,
    /// Two cosignatures are from one cosigner, or the cosignatures are out of order.
    CosignatureOrder,
    /// Two log entry extensions have one type, or the extensions are out of order.
    ExtensionOrder,
    /// The subtree is not valid, does not hold the entry, or the inclusion proof is not one
    /// for the entry and the subtree.
    InclusionProof,
    /// The certificate was not issued by this certification authority.
    Issuer,
    /// The serial number names log number zero.
    LogNumber,
    /// The proof is not an `MTCProof`.
    Proof,
    /// Too few of the cosigners that the policy asks for signed the subtree.
    Quorum,
    /// The serial number is outside the certification authority's range, or revoked.
    Revoked,
    /// The serial number is negative, or above 2<sup>64</sup>-1, or not in its shortest form.
    SerialNumber,
    /// The `signature` field of the `TBSCertificate` is not `id-alg-mtcProof` without
    /// parameters.
    SignatureAlgorithm,
    /// The subtree is one the configuration trusts, and has another hash.
    TrustedSubtree,
}

/// Verifies the proof of a Merkle Tree certificate, as a signature algorithm that a path
/// builder can use for the certificates of one certification authority.
#[derive(Debug)]
pub(super) struct ProofVerifier<'a> {
    pub(super) ca: &'a MerkleTreeCa,
    pub(super) hash: LogHash,
}

impl SignatureVerificationAlgorithm for ProofVerifier<'_> {
    /// `message` is the encoding of a `TBSCertificate`, and `signature` is the `MTCProof`
    /// from the `signatureValue` of its certificate.
    fn verify_signature(
        &self,
        public_key: &[u8],
        message: &[u8],
        signature: &[u8],
    ) -> Result<(), InvalidSignature> {
        // A proof is checked against a certification authority's whole configuration, not
        // against a key alone. Refuse to stand in for any key but that authority's.
        if public_key != self.ca.cosigner.public_key() {
            return Err(InvalidSignature);
        }

        self.ca
            .verify_proof(self.hash.0, message, signature)
            .map_err(|_| InvalidSignature)
    }

    fn public_key_alg_id(&self) -> AlgorithmIdentifier {
        self.ca
            .cosigner
            .algorithm
            .public_key_alg_id()
    }

    fn signature_alg_id(&self) -> AlgorithmIdentifier {
        AlgorithmIdentifier::from_slice(MTC_PROOF_ALGORITHM)
    }
}

/// A subtree of an issuance log, with the hash that a cosigner has to have signed for it.
struct SignedSubtree {
    log_origin: Vec<u8>,
    subtree: Subtree,
    hash: Output,
}

impl SignedSubtree {
    /// Whether `signature` is `cosigner`'s signature of this subtree.
    fn is_signed_by(&self, cosigner: &Cosigner, signature: &[u8]) -> bool {
        let Some(message) = self.message(&cosigner.id) else {
            return false;
        };

        cosigner
            .algorithm
            .verify_signature(cosigner.public_key(), &message, signature)
            .is_ok()
    }

    /// The `CosignedSubtree` that the cosigner with this ID signs (Section 5.3.1).
    ///
    /// ```text
    /// struct {
    ///     uint8 label[12] = "subtree/v1\n\0";
    ///     opaque cosigner_name<1..2^8-1>;
    ///     uint64 timestamp;
    ///     opaque log_origin<1..2^8-1>;
    ///     uint64 start;
    ///     uint64 end;
    ///     HashValue subtree_hash;
    /// } CosignedSubtree;
    /// ```
    ///
    /// The timestamp of a signature in a certificate is zero (Section 6.2).
    fn message(&self, cosigner: &TrustAnchorId) -> Option<Vec<u8>> {
        let cosigner_name = cosigner.signed_name();

        let mut message = Vec::new();
        message.extend(COSIGNED_SUBTREE_LABEL);
        message.push(u8::try_from(cosigner_name.len()).ok()?);
        message.extend(cosigner_name);
        message.extend(0u64.to_be_bytes());
        message.push(u8::try_from(self.log_origin.len()).ok()?);
        message.extend(&self.log_origin);
        message.extend(self.subtree.start().to_be_bytes());
        message.extend(self.subtree.end().to_be_bytes());
        message.extend(self.hash.as_ref());
        Some(message)
    }
}

/// The hash of the log entry for a certificate: `HASH(0x00 || MTCLogEntry)`.
///
/// Section 7.2 describes how to compute it in one pass over the `TBSCertificate`. The entry
/// is the proof's log entry extensions, the entry type, and then the contents of a
/// `TBSCertificateLogEntry` (Section 5.2.1): the fields of the `TBSCertificate`, without its
/// serial number and signature algorithm, and with the hash of the subject's public key
/// where the key was.
fn entry_hash(hash: &dyn Hash, tbs: &TbsCertificate<'_>, extensions: &[u8]) -> Option<Output> {
    let public_key_hash = hash.hash(tbs.subject_public_key_info);
    // The hash goes into an OCTET STRING whose length has to fit in one byte.
    let public_key_hash_len = u8::try_from(public_key_hash.as_ref().len())
        .ok()
        .filter(|len| *len < 0x80)?;

    let mut entry = hash.start();
    entry.update(&[LEAF_PREFIX]);
    entry.update(extensions);
    entry.update(&TBS_CERT_ENTRY.to_be_bytes());
    entry.update(tbs.version);
    entry.update(tbs.issuer_validity_subject);
    entry.update(tbs.subject_public_key_algorithm);
    entry.update(&[DER_OCTET_STRING, public_key_hash_len]);
    entry.update(public_key_hash.as_ref());
    entry.update(tbs.after_subject_public_key_info);
    Some(entry.finish())
}

/// The contents of the `AlgorithmIdentifier` of a Merkle Tree certificate: the object
/// identifier `id-alg-mtcProof`, `1.3.6.1.5.5.7.6.67`, and no parameters (Section 6.2).
pub(super) const MTC_PROOF_ALGORITHM: &[u8] =
    &[0x06, 0x08, 0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x06, 0x43];

/// What every `CosignedSubtree` starts with.
const COSIGNED_SUBTREE_LABEL: &[u8; 12] = b"subtree/v1\n\0";

/// The `MTCLogEntryType` of an entry for a certificate.
const TBS_CERT_ENTRY: u16 = 1;

const DER_OCTET_STRING: u8 = 0x04;
