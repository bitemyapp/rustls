//! Benchmarks of verifying the Merkle Tree certificates of `tests/data/mtc`, beside the
//! same verification of the certificate chains of `test-ca`.
//!
//! Run them with:
//!
//! ```text
//! RUSTFLAGS=--cfg=bench cargo bench -p rustls-test --bench merkle_tree_certs
//! ```

#![cfg(bench)]
#![cfg_attr(bench, feature(test))]

extern crate test;

use core::time::Duration;

use pki_types::pem::PemObject;
use pki_types::{
    CertificateDer, ServerName, SignatureVerificationAlgorithm, SubjectPublicKeyInfoDer, UnixTime,
};
use rustls::RootCertStore;
use rustls::client::WebPkiServerVerifier;
use rustls::client::danger::{ServerIdentity, ServerVerifier};
use rustls::crypto::Identity;
use rustls::mtc::{Cosigner, CosignerPolicy, MerkleTreeCa, TrustedSubtree};
use rustls_aws_lc_rs as provider;
use rustls_test::KeyType;

/// A proof with the signature of the certification authority: ML-DSA-44.
#[bench]
fn merkle_tree_signed_by_ca(b: &mut test::Bencher) {
    let context = Context::merkle_tree(cert!("cert_5_0.pem"), ca(CosignerPolicy::ca_only()));
    b.iter(|| context.verify_once());
}

/// A proof with six signatures, of which the policy asks for the certification authority's
/// and those of two witnesses: ML-DSA-44 twice, and ECDSA P-256.
#[bench]
fn merkle_tree_signed_by_ca_and_two_witnesses(b: &mut test::Bencher) {
    let policy = CosignerPolicy::quorum(witnesses(), 2).unwrap();
    let context = Context::merkle_tree(cert!("cert_5_2.pem"), ca(policy));
    b.iter(|| context.verify_once());
}

/// The same proof, under a policy that asks for all six signatures: ML-DSA-44 twice,
/// ML-DSA-65, ML-DSA-87, ECDSA P-256 and Ed25519.
#[bench]
fn merkle_tree_signed_by_ca_and_five_witnesses(b: &mut test::Bencher) {
    let policy = CosignerPolicy::quorum(witnesses(), 5).unwrap();
    let context = Context::merkle_tree(cert!("cert_5_2.pem"), ca(policy));
    b.iter(|| context.verify_once());
}

/// A proof without signatures, for a subtree that the configuration trusts.
#[bench]
fn merkle_tree_trusted_subtree(b: &mut test::Bencher) {
    let ca = ca(CosignerPolicy::ca_only())
        .with_trusted_subtrees([TrustedSubtree::new(1, 0, 8, &LANDMARK_SUBTREE_HASH).unwrap()])
        .unwrap();
    let context = Context::merkle_tree(cert!("cert_5_4.pem"), ca);
    b.iter(|| context.verify_once());
}

#[bench]
fn chain_ecdsa_p256(b: &mut test::Bencher) {
    let context = Context::chain(KeyType::EcdsaP256);
    b.iter(|| context.verify_once());
}

#[bench]
fn chain_ed25519(b: &mut test::Bencher) {
    let context = Context::chain(KeyType::Ed25519);
    b.iter(|| context.verify_once());
}

#[bench]
fn chain_rsa_2048(b: &mut test::Bencher) {
    let context = Context::chain(KeyType::Rsa2048);
    b.iter(|| context.verify_once());
}

struct Context {
    identity: Identity<'static>,
    server_name: ServerName<'static>,
    now: UnixTime,
    verifier: WebPkiServerVerifier,
}

impl Context {
    /// A Merkle Tree certificate, and a verifier that trusts `ca`.
    fn merkle_tree(certificate: CertificateDer<'static>, ca: MerkleTreeCa) -> Self {
        Self::new(
            Identity::from_cert_chain(vec![certificate]).unwrap(),
            WebPkiServerVerifier::builder(
                RootCertStore::empty().into(),
                &provider::DEFAULT_PROVIDER,
            )
            .with_merkle_tree_cas([ca])
            .build()
            .unwrap(),
        )
    }

    /// The chain of an end-entity certificate, an intermediate and a root with keys of
    /// one type, and a verifier that trusts the root.
    fn chain(key_type: KeyType) -> Self {
        Self::new(
            (*key_type.identity()).clone(),
            WebPkiServerVerifier::builder(
                key_type.client_root_store(),
                &provider::DEFAULT_PROVIDER,
            )
            .build()
            .unwrap(),
        )
    }

    fn new(identity: Identity<'static>, verifier: WebPkiServerVerifier) -> Self {
        Self {
            identity,
            server_name: "testserver.com".try_into().unwrap(),
            // 2026-12-18
            now: UnixTime::since_unix_epoch(Duration::from_secs(1_797_552_000)),
            verifier,
        }
    }

    fn verify_once(&self) {
        self.verifier
            .verify_identity(&ServerIdentity::new(
                &self.identity,
                &self.server_name,
                self.now,
            ))
            .unwrap();
    }
}

/// The certification authority that issued the certificates of `tests/data/mtc`.
fn ca(policy: CosignerPolicy) -> MerkleTreeCa {
    let cosigner = Cosigner::new(
        "32473.1".parse().unwrap(),
        provider::ML_DSA_44,
        spki!("ca.spki.pem"),
    )
    .unwrap();
    MerkleTreeCa::new(cosigner, policy).unwrap()
}

/// The five other cosigners of those certificates.
fn witnesses() -> [Cosigner; 5] {
    let witness = |id: &str,
                   algorithm: &'static dyn SignatureVerificationAlgorithm,
                   key: SubjectPublicKeyInfoDer<'static>| {
        Cosigner::new(id.parse().unwrap(), algorithm, key).unwrap()
    };

    [
        witness(
            "32473.2.1",
            provider::ECDSA_P256_SHA256,
            spki!("witness-ecdsa-p256.spki.pem"),
        ),
        witness(
            "32473.2.2",
            provider::ML_DSA_65,
            spki!("witness-ml-dsa-65.spki.pem"),
        ),
        witness(
            "32473.2.3",
            provider::ED25519,
            spki!("witness-ed25519.spki.pem"),
        ),
        witness(
            "32473.2.4",
            provider::ML_DSA_87,
            spki!("witness-ml-dsa-87.spki.pem"),
        ),
        witness(
            "66000.1",
            provider::ML_DSA_44,
            spki!("witness-ml-dsa-44.spki.pem"),
        ),
    ]
}

macro_rules! cert {
    ($name:literal) => {
        CertificateDer::from_pem_slice(include_bytes!(concat!("../tests/data/mtc/", $name)))
            .unwrap()
    };
}
use cert;

macro_rules! spki {
    ($name:literal) => {
        SubjectPublicKeyInfoDer::from_pem_slice(include_bytes!(concat!(
            "../tests/data/mtc/",
            $name
        )))
        .unwrap()
    };
}
use spki;

/// The hash of the subtree `[0, 8)` of the log of `tests/data/mtc`.
const LANDMARK_SUBTREE_HASH: [u8; 32] = [
    0xea, 0xed, 0x48, 0xd3, 0x8d, 0xab, 0x58, 0xd1, 0x0c, 0x11, 0x84, 0x40, 0x43, 0xbe, 0xa1, 0xeb,
    0x0b, 0x30, 0xf7, 0xdc, 0xdb, 0xda, 0x55, 0xe0, 0x25, 0xab, 0xd9, 0x84, 0xd6, 0x70, 0x2e, 0x74,
];
