//! Tests for verifying Merkle Tree certificates with a [`WebPkiServerVerifier`].
//!
//! The certificates in `tests/data/mtc` were issued by the demonstration tool of the IETF
//! PLANTS working group, and the verdicts expected here for their proofs are the ones its
//! verifier gives. `tests/data/mtc/README.md` says how they were made.

#![allow(clippy::disallowed_types, clippy::duplicate_mod)]

use core::hash::Hasher;
use core::time::Duration;
use std::hash::DefaultHasher;
use std::sync::Arc;

use pki_types::pem::PemObject;
use pki_types::{
    CertificateDer, CertificateRevocationListDer, SignatureVerificationAlgorithm,
    SubjectPublicKeyInfoDer, UnixTime,
};
use rustls::client::WebPkiServerVerifier;
use rustls::client::danger::{ServerIdentity, ServerVerifier};
use rustls::crypto::{CryptoProvider, Identity};
use rustls::error::{CertificateError, Error, ExtendedKeyPurpose};
use rustls::mtc::{
    Cosigner, CosignerPolicy, MerkleTreeCa, MerkleTreeConfigError, TrustAnchorId, TrustedSubtree,
};
use rustls::{ClientConfig, RootCertStore, ServerConfig};
use rustls_test::{
    ErrorFromPeer, KeyType, make_pair_for_arc_configs, server_name, webpki_server_verifier_builder,
};
use x509_parser::certificate::X509Certificate;
use x509_parser::prelude::FromDer;

use super::provider;

/// The verdicts of the reference verifier for every certificate, as `README.md` lists them.
#[test]
fn agrees_with_the_reference_verifier() {
    // The reference's default policy, and the policy of `policy.txt`.
    let ca_only = verifier_for(issuing_ca(CosignerPolicy::ca_only()));
    let policy = verifier_for(
        issuing_ca(CosignerPolicy::quorum(witnesses(), 2).unwrap())
            .with_trusted_subtrees(landmark_subtrees())
            .unwrap(),
    );

    // 2020-06-01, when every certificate is in its validity period.
    let now = UnixTime::since_unix_epoch(Duration::from_secs(1_590_969_600));

    for (name, certificate, accepted_ca_only, accepted_policy) in [
        ("cert_5_0.pem", cert!("cert_5_0.pem"), true, false),
        ("cert_5_1.pem", cert!("cert_5_1.pem"), true, false),
        ("cert_5_2.pem", cert!("cert_5_2.pem"), true, true),
        ("cert_5_3.pem", cert!("cert_5_3.pem"), false, false),
        ("cert_5_4.pem", cert!("cert_5_4.pem"), false, true),
        ("cert_5_5.pem", cert!("cert_5_5.pem"), false, false),
        ("cert_5_6.pem", cert!("cert_5_6.pem"), false, false),
        ("cert_5_7.pem", cert!("cert_5_7.pem"), false, false),
        ("cert_5_8.pem", cert!("cert_5_8.pem"), true, false),
        ("cert_5_9.pem", cert!("cert_5_9.pem"), true, true),
        ("cert_5_10.pem", cert!("cert_5_10.pem"), false, false),
        ("cert_7_0.pem", cert!("cert_7_0.pem"), true, false),
        ("cert_7_1.pem", cert!("cert_7_1.pem"), false, true),
        ("cert_8_0.pem", cert!("cert_8_0.pem"), true, true),
        ("cert_9_0.pem", cert!("cert_9_0.pem"), true, true),
        ("cert_12_0.pem", cert!("cert_12_0.pem"), true, true),
        ("cert_12_1.pem", cert!("cert_12_1.pem"), false, true),
        ("cert_13_0.pem", cert!("cert_13_0.pem"), true, false),
    ] {
        for (verifier, accepted) in [(&ca_only, accepted_ca_only), (&policy, accepted_policy)] {
            let result = verify_at(verifier, certificate.clone(), "testserver.com", now);
            match name {
                // The reference checks the proof alone. This certificate is for client
                // authentication, which is found before its proof is looked at.
                "cert_8_0.pem" => assert!(matches!(
                    result,
                    Err(Error::InvalidCertificate(
                        CertificateError::InvalidPurposeContext { .. }
                    ))
                )),
                // The same for this one, which is for a certification authority.
                "cert_13_0.pem" => assert!(matches!(
                    result,
                    Err(Error::InvalidCertificate(CertificateError::Other(_)))
                )),
                _ => assert_eq!(result.is_ok(), accepted, "{name}: {result:?}"),
            }
        }
    }
}

/// Certificates with the signatures of the certification authority's own cosigner.
#[test]
fn accepts_certificates_signed_by_the_ca() {
    let verifier = verifier_for(issuing_ca(CosignerPolicy::ca_only()));

    for certificate in [
        // Signed by the certification authority,
        cert!("cert_5_0.pem"),
        // and by one other cosigner,
        cert!("cert_5_1.pem"),
        // and by all five, with every signature algorithm.
        cert!("cert_5_2.pem"),
        // With two cosignatures from cosigners that do not exist, one of them empty.
        cert!("cert_5_8.pem"),
        // For a larger subtree, which takes a longer inclusion proof.
        cert!("cert_5_9.pem"),
        // With log entry extensions.
        cert!("cert_7_0.pem"),
        // The last entry of a subtree that is not a whole power of two.
        cert!("cert_12_0.pem"),
    ] {
        verify(&verifier, certificate, "testserver.com").unwrap();
    }
}

#[test]
fn rejects_certificates_without_a_valid_ca_signature() {
    let verifier = verifier_for(issuing_ca(CosignerPolicy::ca_only()));

    for certificate in [
        // Signed by two other cosigners only.
        cert!("cert_5_3.pem"),
        // Not signed at all: this certificate is for relying parties that trust its subtree.
        cert!("cert_5_4.pem"),
        // One bit of the inclusion proof is flipped, so the signature is for another hash.
        cert!("cert_5_5.pem"),
        // The cosignatures are not in order.
        cert!("cert_5_7.pem"),
    ] {
        assert_eq!(
            verify(&verifier, certificate, "testserver.com").unwrap_err(),
            Error::InvalidCertificate(CertificateError::BadSignature),
        );
    }
}

#[test]
fn rejects_certificates_that_are_not_well_formed() {
    let verifier = verifier_for(issuing_ca(CosignerPolicy::ca_only()));

    // The proof is not a whole number of bytes.
    assert_eq!(
        verify(&verifier, cert!("cert_5_6.pem"), "testserver.com").unwrap_err(),
        Error::InvalidCertificate(CertificateError::BadEncoding),
    );

    // The signature algorithm inside the signed part differs from the one outside it.
    assert!(matches!(
        verify(&verifier, cert!("cert_5_10.pem"), "testserver.com").unwrap_err(),
        Error::InvalidCertificate(CertificateError::Other(_)),
    ));
}

#[test]
fn requires_a_quorum_of_other_cosigners() {
    let verifier = verifier_for(issuing_ca(CosignerPolicy::quorum(witnesses(), 2).unwrap()));

    // Signed by the certification authority and all five witnesses.
    verify(&verifier, cert!("cert_5_2.pem"), "testserver.com").unwrap();

    for certificate in [
        // Signed by the certification authority alone,
        cert!("cert_5_0.pem"),
        // with one witness,
        cert!("cert_5_1.pem"),
        cert!("cert_5_9.pem"),
        cert!("cert_12_0.pem"),
        // and with cosigners that are not in the policy.
        cert!("cert_5_8.pem"),
        // Signed by two witnesses, and not by the certification authority.
        cert!("cert_5_3.pem"),
        // Not signed at all.
        cert!("cert_5_4.pem"),
    ] {
        assert_eq!(
            verify(&verifier, certificate, "testserver.com").unwrap_err(),
            Error::InvalidCertificate(CertificateError::BadSignature),
        );
    }
}

#[test]
fn counts_each_kind_of_witness() {
    // The certificate with every signature satisfies a policy that asks for all of them.
    let all = verifier_for(issuing_ca(CosignerPolicy::quorum(witnesses(), 5).unwrap()));
    verify(&all, cert!("cert_5_2.pem"), "testserver.com").unwrap();

    // A policy that asks for one witness alone is satisfied exactly by the certificates that
    // witness signed.
    for (witness, signed) in witnesses().into_iter().zip([
        // ECDSA P-256
        ["cert_5_1.pem", "cert_5_2.pem"].as_slice(),
        // ML-DSA-65
        &["cert_5_2.pem", "cert_12_0.pem"],
        // Ed25519
        &["cert_5_2.pem", "cert_5_9.pem"],
        // ML-DSA-87
        &["cert_5_2.pem"],
        // ML-DSA-44
        &["cert_5_2.pem"],
    ]) {
        let verifier = verifier_for(issuing_ca(CosignerPolicy::quorum([witness], 1).unwrap()));
        for (name, certificate) in [
            ("cert_5_0.pem", cert!("cert_5_0.pem")),
            ("cert_5_1.pem", cert!("cert_5_1.pem")),
            ("cert_5_2.pem", cert!("cert_5_2.pem")),
            ("cert_5_9.pem", cert!("cert_5_9.pem")),
            ("cert_12_0.pem", cert!("cert_12_0.pem")),
        ] {
            assert_eq!(
                verify(&verifier, certificate, "testserver.com").is_ok(),
                signed.contains(&name),
                "{name}"
            );
        }
    }
}

#[test]
fn a_witness_cannot_stand_in_for_the_ca() {
    // The same keys, with the certification authority's and a witness's swapped.
    let [ecdsa, ..] = witnesses();
    let impostor = MerkleTreeCa::new(
        Cosigner::new(
            CA_ID.parse().unwrap(),
            provider::ECDSA_P256_SHA256,
            spki!("witness-ecdsa-p256.spki.pem"),
        )
        .unwrap(),
        CosignerPolicy::ca_only(),
    )
    .unwrap();
    assert_eq!(ecdsa.id().to_string(), "32473.2.1");

    assert_eq!(
        verify(
            &verifier_for(impostor),
            cert!("cert_5_1.pem"),
            "testserver.com"
        )
        .unwrap_err(),
        Error::InvalidCertificate(CertificateError::BadSignature),
    );
}

#[test]
fn accepts_certificates_for_trusted_subtrees() {
    let ca = issuing_ca(CosignerPolicy::quorum(witnesses(), 2).unwrap())
        .with_trusted_subtrees(landmark_subtrees())
        .unwrap();
    let verifier = verifier_for(ca);

    for certificate in [
        // Without signatures, for the subtrees `[0, 8)` and `[8, 13)`.
        cert!("cert_5_4.pem"),
        cert!("cert_7_1.pem"),
        cert!("cert_12_1.pem"),
        // With too few signatures for the policy, for the same subtrees.
        cert!("cert_5_9.pem"),
        cert!("cert_12_0.pem"),
        // With enough signatures, for a subtree that is not trusted.
        cert!("cert_5_2.pem"),
    ] {
        verify(&verifier, certificate, "testserver.com").unwrap();
    }

    for certificate in [
        // With too few signatures, for a subtree that is not trusted.
        cert!("cert_5_0.pem"),
        cert!("cert_5_1.pem"),
        cert!("cert_7_0.pem"),
    ] {
        assert_eq!(
            verify(&verifier, certificate, "testserver.com").unwrap_err(),
            Error::InvalidCertificate(CertificateError::BadSignature),
        );
    }
}

#[test]
fn rejects_certificates_for_a_trusted_subtree_with_another_hash() {
    // The hashes of the two subtrees, swapped. No signature makes up for the difference:
    // `cert_5_9.pem` and `cert_12_0.pem` are signed by the certification authority.
    let [first, second] = LANDMARK_SUBTREE_HASHES;
    let ca = issuing_ca(CosignerPolicy::ca_only())
        .with_trusted_subtrees([
            TrustedSubtree::new(1, 0, 8, &second).unwrap(),
            TrustedSubtree::new(1, 8, 13, &first).unwrap(),
        ])
        .unwrap();
    let verifier = verifier_for(ca);

    for certificate in [
        cert!("cert_5_4.pem"),
        cert!("cert_5_9.pem"),
        cert!("cert_7_1.pem"),
        cert!("cert_12_0.pem"),
        cert!("cert_12_1.pem"),
    ] {
        assert_eq!(
            verify(&verifier, certificate, "testserver.com").unwrap_err(),
            Error::InvalidCertificate(CertificateError::BadSignature),
        );
    }

    // A certificate for another subtree is not affected.
    verify(&verifier, cert!("cert_5_0.pem"), "testserver.com").unwrap();

    // Nor is one for the same range of entries in another log.
    let other_log = issuing_ca(CosignerPolicy::ca_only())
        .with_trusted_subtrees([TrustedSubtree::new(2, 0, 8, &second).unwrap()])
        .unwrap();
    verify(
        &verifier_for(other_log),
        cert!("cert_5_9.pem"),
        "testserver.com",
    )
    .unwrap();
}

#[test]
fn rejects_revoked_serial_numbers() {
    // The certificates named `cert_5_*.pem` are for entry 5 of log 1.
    let serial = (1 << 48) | 5;

    for revoked in [
        serial..=serial,
        (1 << 48)..=serial,
        serial..=u64::MAX,
        0..=u64::MAX,
    ] {
        let ca = issuing_ca(CosignerPolicy::ca_only())
            .with_trusted_subtrees(landmark_subtrees())
            .unwrap()
            .with_revoked_serial_numbers([(1 << 48)..=(1 << 48) + 1, revoked])
            .unwrap();
        let verifier = verifier_for(ca);

        // With signatures, and for a trusted subtree.
        for certificate in [cert!("cert_5_0.pem"), cert!("cert_5_4.pem")] {
            assert_eq!(
                verify(&verifier, certificate, "testserver.com").unwrap_err(),
                Error::InvalidCertificate(CertificateError::Revoked),
            );
        }
    }

    // Ranges that end just before the serial number, or start just after it.
    let ca = issuing_ca(CosignerPolicy::ca_only())
        .with_revoked_serial_numbers([(1 << 48)..=serial - 1, serial + 1..=u64::MAX])
        .unwrap();
    let verifier = verifier_for(ca);
    verify(&verifier, cert!("cert_5_0.pem"), "testserver.com").unwrap();
    assert_eq!(
        verify(&verifier, cert!("cert_7_0.pem"), "testserver.com").unwrap_err(),
        Error::InvalidCertificate(CertificateError::Revoked),
    );
}

#[test]
fn rejects_serial_numbers_outside_the_range_of_the_ca() {
    let serial = (1 << 48) | 5;

    for (serials, accepted) in [
        (serial..=serial, true),
        ((1 << 48)..=serial, true),
        (serial..=u64::MAX, true),
        ((1 << 48)..=serial - 1, false),
        (serial + 1..=u64::MAX, false),
        // Log 2 only.
        ((2 << 48)..=(3 << 48) - 1, false),
    ] {
        let ca = issuing_ca(CosignerPolicy::ca_only())
            .with_serial_numbers(serials)
            .unwrap();
        let result = verify(&verifier_for(ca), cert!("cert_5_0.pem"), "testserver.com");
        match accepted {
            true => drop(result.unwrap()),
            false => assert_eq!(
                result.unwrap_err(),
                Error::InvalidCertificate(CertificateError::Revoked),
            ),
        }
    }
}

/// What a proof does not cover is checked as for any other certificate.
#[test]
fn checks_the_rest_of_the_certificate() {
    let verifier = verifier_for(issuing_ca(CosignerPolicy::ca_only()));

    // The name of the server.
    verify(&verifier, cert!("cert_5_0.pem"), "localhost").unwrap();
    assert!(matches!(
        verify(&verifier, cert!("cert_5_0.pem"), "example.com").unwrap_err(),
        Error::InvalidCertificate(CertificateError::NotValidForNameContext { .. }),
    ));

    // The validity period: 2020-01-01 to 2049-12-31.
    let not_before = UnixTime::since_unix_epoch(Duration::from_secs(1_577_836_800));
    let not_after = UnixTime::since_unix_epoch(Duration::from_secs(2_524_607_999));
    let too_early = UnixTime::since_unix_epoch(Duration::from_secs(1_577_836_799));
    let too_late = UnixTime::since_unix_epoch(Duration::from_secs(2_524_608_000));
    for now in [not_before, not_after] {
        assert_eq!(
            verify_at(&verifier, cert!("cert_5_0.pem"), "testserver.com", now).unwrap(),
            Some(not_after),
        );
    }
    assert_eq!(
        verify_at(
            &verifier,
            cert!("cert_5_0.pem"),
            "testserver.com",
            too_early
        )
        .unwrap_err(),
        Error::InvalidCertificate(CertificateError::NotValidYetContext {
            time: too_early,
            not_before,
        }),
    );
    assert_eq!(
        verify_at(&verifier, cert!("cert_5_0.pem"), "testserver.com", too_late).unwrap_err(),
        Error::InvalidCertificate(CertificateError::ExpiredContext {
            time: too_late,
            not_after,
        }),
    );

    // A certificate that expired on 2021-01-01, with a valid proof.
    assert!(matches!(
        verify(&verifier, cert!("cert_9_0.pem"), "testserver.com").unwrap_err(),
        Error::InvalidCertificate(CertificateError::ExpiredContext { .. }),
    ));

    // A certificate for client authentication only, with a valid proof.
    assert_eq!(
        verify(&verifier, cert!("cert_8_0.pem"), "testserver.com").unwrap_err(),
        Error::InvalidCertificate(CertificateError::InvalidPurposeContext {
            required: ExtendedKeyPurpose::ServerAuth,
            presented: vec![ExtendedKeyPurpose::ClientAuth],
        }),
    );
}

#[test]
fn rejects_certificates_of_an_unknown_ca() {
    // The same key, under another ID.
    let other = MerkleTreeCa::new(
        Cosigner::new(
            "32473.9".parse().unwrap(),
            provider::ML_DSA_44,
            spki!("ca.spki.pem"),
        )
        .unwrap(),
        CosignerPolicy::ca_only(),
    )
    .unwrap();

    assert_eq!(
        verify(
            &verifier_for(other.clone()),
            cert!("cert_5_0.pem"),
            "testserver.com"
        )
        .unwrap_err(),
        Error::InvalidCertificate(CertificateError::UnknownIssuer),
    );

    // Among several certification authorities, the one that a certificate names as its
    // issuer is the one that verifies it.
    let issuer = issuing_ca(CosignerPolicy::ca_only());
    for cas in [[other.clone(), issuer.clone()], [issuer, other]] {
        let verifier = webpki_server_verifier_builder(RootCertStore::empty().into(), &PROVIDER)
            .with_merkle_tree_cas(cas)
            .build()
            .unwrap();
        verify(&verifier, cert!("cert_5_0.pem"), "testserver.com").unwrap();
    }
}

/// A certification authority with a Merkle Tree certificate is not a way to trust what it
/// issued. Section 12.9 of the draft lets a relying party forbid such authorities.
#[test]
fn rejects_certificates_of_a_subordinate_ca() {
    let subordinate = cert!("cert_13_0.pem");
    let end_entity = cert!("subordinate.end.pem");
    let chain = Identity::from_cert_chain(vec![end_entity.clone(), subordinate.clone()]).unwrap();
    let name = server_name("testserver.com");

    let cas_only = verifier_for(issuing_ca(CosignerPolicy::ca_only()));
    let with_roots =
        webpki_server_verifier_builder(KeyType::EcdsaP256.client_root_store(), &PROVIDER)
            .with_merkle_tree_cas([issuing_ca(CosignerPolicy::ca_only())])
            .build()
            .unwrap();

    for verifier in [&cas_only, &with_roots] {
        // What it issued is not a Merkle Tree certificate, and no root certificate leads to
        // it.
        assert_eq!(
            verifier
                .verify_identity(&ServerIdentity::new(&chain, &name, UnixTime::now()))
                .unwrap_err(),
            Error::InvalidCertificate(CertificateError::UnknownIssuer),
        );

        // Its own certificate is not one for a server.
        let error = verify(verifier, subordinate.clone(), "testserver.com").unwrap_err();
        assert!(
            matches!(error, Error::InvalidCertificate(CertificateError::Other(_)))
                && format!("{error:?}").contains("CaUsedAsEndEntity"),
            "{error:?}"
        );
    }

    // The chain is sound otherwise: it is accepted by a verifier that has the authority's
    // certificate as a root certificate.
    let mut roots = RootCertStore::empty();
    roots.add(subordinate).unwrap();
    let as_root = webpki_server_verifier_builder(roots.into(), &PROVIDER)
        .build()
        .unwrap();
    verify(&as_root, end_entity, "testserver.com").unwrap();
}

/// A certificate may have 65,534 bytes after its first four, like every other certificate.
///
/// A proof may be longer, with up to 2<sup>24</sup>-1 bytes of signatures. A certificate with
/// such a proof is not read.
#[test]
fn accepts_certificates_of_up_to_64_kib() {
    let verifier = verifier_for(issuing_ca(CosignerPolicy::ca_only()));

    // `certificate` with one more signature, of a cosigner that the verifier does not know,
    // which is as long as makes the certificate `extra` bytes longer than the longest.
    let padded = |certificate: CertificateDer<'_>, extra: usize| {
        let shortest = with_unknown_cosignature(&certificate, &[]);
        let room = 4 + 0xfffe - shortest.len();
        let padded = with_unknown_cosignature(&certificate, &vec![0x5a; room + extra]);
        assert_eq!(padded.len(), 4 + 0xfffe + extra);
        (shortest, padded)
    };

    let (shortest, longest) = padded(cert!("cert_5_0.pem"), 0);
    verify(&verifier, shortest, "testserver.com").unwrap();
    verify(&verifier, longest, "testserver.com").unwrap();

    // The proof of the longest certificate is checked like any other: this one has a bit of
    // its inclusion proof flipped.
    let (_, longest) = padded(cert!("cert_5_5.pem"), 0);
    assert_eq!(
        verify(&verifier, longest, "testserver.com").unwrap_err(),
        Error::InvalidCertificate(CertificateError::BadSignature),
    );

    let (_, too_long) = padded(cert!("cert_5_0.pem"), 1);
    assert_eq!(
        verify(&verifier, too_long, "testserver.com").unwrap_err(),
        Error::InvalidCertificate(CertificateError::BadEncoding),
    );
}

/// Merkle Tree certification authorities and root certificates do not stand in for each other.
#[test]
fn keeps_merkle_tree_cas_apart_from_roots() {
    let kt = KeyType::EcdsaP256;
    let now = UnixTime::now();

    // A verifier with root certificates only does not accept a Merkle Tree certificate.
    let roots_only = webpki_server_verifier_builder(kt.client_root_store(), &PROVIDER)
        .build()
        .unwrap();
    assert!(matches!(
        verify(&roots_only, cert!("cert_5_0.pem"), "testserver.com").unwrap_err(),
        Error::InvalidCertificate(CertificateError::UnknownIssuer),
    ));

    // A verifier with both accepts both kinds.
    let both = webpki_server_verifier_builder(kt.client_root_store(), &PROVIDER)
        .with_merkle_tree_cas([issuing_ca(CosignerPolicy::ca_only())])
        .build()
        .unwrap();
    verify(&both, cert!("cert_5_0.pem"), "testserver.com").unwrap();
    both.verify_identity(&ServerIdentity::new(
        &kt.identity(),
        &server_name("testserver.com"),
        now,
    ))
    .unwrap();

    // A verifier with Merkle Tree certification authorities only does not accept a
    // certificate that is signed directly, even when the key that signed it is the key of
    // one of its cosigners.
    let Identity::X509(chain) = &*kt.identity() else {
        panic!("expected a certificate chain");
    };
    let (_, issuer) = X509Certificate::from_der(&chain.intermediates[0]).unwrap();
    let issuer_key = SubjectPublicKeyInfoDer::from(issuer.public_key().raw);
    let cas_only = verifier_for(
        MerkleTreeCa::new(
            Cosigner::new(
                CA_ID.parse().unwrap(),
                provider::ECDSA_P256_SHA256,
                issuer_key,
            )
            .unwrap(),
            CosignerPolicy::ca_only(),
        )
        .unwrap(),
    );
    assert!(matches!(
        cas_only
            .verify_identity(&ServerIdentity::new(
                &kt.identity(),
                &server_name("testserver.com"),
                now,
            ))
            .unwrap_err(),
        Error::InvalidCertificate(CertificateError::UnknownIssuer),
    ));
}

/// A Merkle Tree certification authority signs its certificate revocation lists with its
/// cosigner key.
#[test]
fn checks_certificate_revocation_lists() {
    // A list of the certification authority that revokes entry 5 of log 1, signed with
    // ML-DSA-44.
    let crl = CertificateRevocationListDer::from_pem_slice(include_bytes!(
        "../data/mtc/ca.revoked.crl.pem"
    ))
    .unwrap();
    let ca = issuing_ca(CosignerPolicy::ca_only())
        .with_trusted_subtrees(landmark_subtrees())
        .unwrap();

    let verifier = webpki_server_verifier_builder(RootCertStore::empty().into(), &PROVIDER)
        .with_merkle_tree_cas([ca.clone()])
        .with_crls([crl])
        .build()
        .unwrap();

    // With signatures, and for a trusted subtree.
    for certificate in [
        cert!("cert_5_0.pem"),
        cert!("cert_5_2.pem"),
        cert!("cert_5_4.pem"),
    ] {
        assert_eq!(
            verify(&verifier, certificate, "testserver.com").unwrap_err(),
            Error::InvalidCertificate(CertificateError::Revoked),
        );
    }

    // Certificates for other entries are not revoked.
    for certificate in [
        cert!("cert_7_0.pem"),
        cert!("cert_7_1.pem"),
        cert!("cert_12_0.pem"),
    ] {
        verify(&verifier, certificate, "testserver.com").unwrap();
    }

    // A list of another certification authority says nothing of these certificates.
    let unrelated = KeyType::EcdsaP256.end_entity_crl();
    let builder = webpki_server_verifier_builder(RootCertStore::empty().into(), &PROVIDER)
        .with_merkle_tree_cas([ca])
        .with_crls([unrelated]);
    assert_eq!(
        verify(
            &builder.clone().build().unwrap(),
            cert!("cert_5_0.pem"),
            "testserver.com"
        )
        .unwrap_err(),
        Error::InvalidCertificate(CertificateError::UnknownRevocationStatus),
    );
    verify(
        &builder
            .allow_unknown_revocation_status()
            .build()
            .unwrap(),
        cert!("cert_5_0.pem"),
        "testserver.com",
    )
    .unwrap();
}

#[test]
fn handshakes_with_a_merkle_tree_certificate() {
    let kt = KeyType::EcdsaP256;
    let ca = issuing_ca(CosignerPolicy::quorum(witnesses(), 2).unwrap())
        .with_trusted_subtrees(landmark_subtrees())
        .unwrap();

    for (certificate, accepted) in [
        // Signed by the certification authority and five witnesses: 13 kB.
        (cert!("cert_5_2.pem"), true),
        // Not signed, for a trusted subtree: 0.4 kB.
        (cert!("cert_5_4.pem"), true),
        // Signed by the certification authority alone.
        (cert!("cert_5_0.pem"), false),
    ] {
        let server_config = ServerConfig::builder(Arc::new(PROVIDER))
            .with_no_client_auth()
            .with_single_cert(
                Arc::new(Identity::from_cert_chain(vec![certificate]).unwrap()),
                kt.key(),
            )
            .unwrap();
        let client_config = ClientConfig::builder(Arc::new(PROVIDER))
            .with_webpki_verifier(Arc::new(verifier_for(ca.clone())))
            .with_no_client_auth()
            .unwrap();

        let (mut client, mut server, mut buffers) =
            make_pair_for_arc_configs(&Arc::new(client_config), &Arc::new(server_config));
        let result = buffers.handshake_until_error(&mut client, &mut server);
        match accepted {
            true => drop(result.unwrap()),
            false => assert_eq!(
                result.unwrap_err(),
                ErrorFromPeer::Client(Error::InvalidCertificate(CertificateError::BadSignature)),
            ),
        }
    }
}

#[test]
fn refuses_inconsistent_configuration() {
    // A key for another signature algorithm.
    assert_eq!(
        Cosigner::new(
            CA_ID.parse().unwrap(),
            provider::ML_DSA_65,
            spki!("ca.spki.pem")
        )
        .unwrap_err(),
        MerkleTreeConfigError::PublicKeyAlgorithmMismatch,
    );
    assert_eq!(
        Cosigner::new(
            CA_ID.parse().unwrap(),
            provider::ML_DSA_44,
            SubjectPublicKeyInfoDer::from(&b"\x30\x03\x02\x01\x00"[..]),
        )
        .unwrap_err(),
        MerkleTreeConfigError::InvalidPublicKey,
    );

    // A quorum that cannot be met, one that asks for nothing, and one that counts a
    // cosigner twice.
    let [first, second, ..] = witnesses();
    for (cosigners, required, error) in [
        (vec![first.clone()], 2, MerkleTreeConfigError::InvalidQuorum),
        (vec![first.clone()], 0, MerkleTreeConfigError::InvalidQuorum),
        (vec![], 0, MerkleTreeConfigError::InvalidQuorum),
        (
            vec![first.clone(), second, first.clone()],
            2,
            MerkleTreeConfigError::DuplicateCosigner,
        ),
    ] {
        assert_eq!(
            CosignerPolicy::quorum(cosigners, required).unwrap_err(),
            error
        );
    }

    // A policy that counts the certification authority's own cosigner as a witness.
    assert_eq!(
        MerkleTreeCa::new(
            ca_cosigner(),
            CosignerPolicy::quorum([first, ca_cosigner()], 1).unwrap(),
        )
        .unwrap_err(),
        MerkleTreeConfigError::DuplicateCosigner,
    );

    // Serial numbers that no Merkle Tree certificate has.
    #[expect(clippy::reversed_empty_ranges)]
    for serials in [0..=u64::MAX, (1 << 48) - 1..=1 << 48, (2 << 48)..=1 << 48] {
        assert_eq!(
            issuing_ca(CosignerPolicy::ca_only())
                .with_serial_numbers(serials)
                .unwrap_err(),
            MerkleTreeConfigError::InvalidSerialRange,
        );
    }

    // A revoked range that revokes nothing, before and after one that does.
    #[expect(clippy::reversed_empty_ranges)]
    for ranges in [
        [(2 << 48)..=1 << 48, (1 << 48)..=2 << 48],
        [(1 << 48)..=2 << 48, 5..=4],
    ] {
        assert_eq!(
            issuing_ca(CosignerPolicy::ca_only())
                .with_revoked_serial_numbers(ranges)
                .unwrap_err(),
            MerkleTreeConfigError::InvalidSerialRange,
        );
    }

    // Subtrees that no log has.
    let hash = [0; 32];
    for (log_number, start, end, hash) in [
        // Log numbers start at one.
        (0, 0, 8, &hash[..]),
        // Empty.
        (1, 8, 8, &hash),
        // Backwards.
        (1, 8, 0, &hash),
        // Not aligned to its size.
        (1, 4, 13, &hash),
        (1, 1, 3, &hash),
        // Larger than a log can be.
        (1, 0, 1 << 48, &hash),
        // Not a SHA-256 hash.
        (1, 0, 8, &hash[..31]),
        (1, 0, 8, &[0; 48]),
    ] {
        assert_eq!(
            TrustedSubtree::new(log_number, start, end, hash).unwrap_err(),
            MerkleTreeConfigError::InvalidTrustedSubtree,
            "log {log_number} [{start}, {end})"
        );
    }
    TrustedSubtree::new(1, 0, (1 << 48) - 1, &hash).unwrap();
    TrustedSubtree::new(u16::MAX, 4, 6, &hash).unwrap();

    // Two hashes for one subtree. The same hash twice is one subtree.
    let [first, second] = LANDMARK_SUBTREE_HASHES;
    let ca = issuing_ca(CosignerPolicy::ca_only())
        .with_trusted_subtrees([
            TrustedSubtree::new(1, 0, 8, &first).unwrap(),
            TrustedSubtree::new(1, 0, 8, &first).unwrap(),
        ])
        .unwrap();
    assert_eq!(
        ca.with_trusted_subtrees([TrustedSubtree::new(1, 0, 8, &second).unwrap()])
            .unwrap_err(),
        MerkleTreeConfigError::ConflictingTrustedSubtrees,
    );
}

#[test]
fn refuses_to_build_an_inconsistent_verifier() {
    use rustls::client::VerifierBuilderError;

    // Nothing to trust at all.
    assert!(matches!(
        webpki_server_verifier_builder(RootCertStore::empty().into(), &PROVIDER)
            .build()
            .unwrap_err(),
        VerifierBuilderError::NoRootAnchors,
    ));

    // The same certification authority twice.
    assert!(matches!(
        webpki_server_verifier_builder(RootCertStore::empty().into(), &PROVIDER)
            .with_merkle_tree_cas([issuing_ca(CosignerPolicy::ca_only())])
            .with_merkle_tree_cas([issuing_ca(CosignerPolicy::ca_only())])
            .build()
            .unwrap_err(),
        VerifierBuilderError::DuplicateMerkleTreeCa,
    ));

    // A crypto provider without SHA-256.
    let sha384_only = CryptoProvider {
        tls12_cipher_suites: Default::default(),
        tls13_cipher_suites: PROVIDER
            .tls13_cipher_suites
            .iter()
            .copied()
            .filter(|suite| {
                suite.common.hash_provider.algorithm() == rustls::crypto::HashAlgorithm::SHA384
            })
            .collect(),
        ..PROVIDER
    };
    assert!(
        !sha384_only
            .tls13_cipher_suites
            .is_empty()
    );
    assert!(matches!(
        webpki_server_verifier_builder(RootCertStore::empty().into(), &sha384_only)
            .with_merkle_tree_cas([issuing_ca(CosignerPolicy::ca_only())])
            .build()
            .unwrap_err(),
        VerifierBuilderError::MerkleTreeHashUnavailable,
    ));

    // Without Merkle Tree certification authorities, that provider is as good as any.
    webpki_server_verifier_builder(KeyType::EcdsaP256.client_root_store(), &sha384_only)
        .build()
        .unwrap();
}

/// A proof holds for its certificate bit for bit.
#[test]
fn rejects_every_change_of_one_bit() {
    let ca = issuing_ca(CosignerPolicy::ca_only())
        .with_trusted_subtrees(landmark_subtrees())
        .unwrap();
    let verifier = verifier_for(ca);

    // With the signature of the certification authority, and for a trusted subtree.
    for certificate in [cert!("cert_5_0.pem"), cert!("cert_5_4.pem")] {
        verify(&verifier, certificate.clone(), "testserver.com").unwrap();

        for bit in 0..certificate.len() * 8 {
            let mut changed = certificate.to_vec();
            changed[bit / 8] ^= 1 << (bit % 8);
            assert!(
                verify(&verifier, changed.into(), "testserver.com").is_err(),
                "bit {bit}"
            );
        }

        for len in 0..certificate.len() {
            let truncated = certificate[..len].to_vec();
            verify(&verifier, truncated.into(), "testserver.com").unwrap_err();
        }
    }
}

/// A session is resumed only under the configuration it was made with, which a verifier
/// describes by a hash.
#[test]
fn configuration_is_part_of_the_verifier_hash() {
    let hash = |ca: MerkleTreeCa| {
        let mut hasher = DefaultHasher::new();
        verifier_for(ca).hash_config(&mut hasher);
        hasher.finish()
    };
    let ca = || issuing_ca(CosignerPolicy::ca_only());

    let serial = (1 << 48) | 5;
    let [first, second] = LANDMARK_SUBTREE_HASHES;
    let hashes = [
        hash(ca()),
        hash(issuing_ca(CosignerPolicy::quorum(witnesses(), 2).unwrap())),
        hash(issuing_ca(CosignerPolicy::quorum(witnesses(), 3).unwrap())),
        hash(
            ca().with_revoked_serial_numbers(Some(serial..=serial))
                .unwrap(),
        ),
        hash(
            ca().with_revoked_serial_numbers(Some(serial..=serial + 1))
                .unwrap(),
        ),
        hash(
            ca().with_serial_numbers(serial..=u64::MAX)
                .unwrap(),
        ),
        hash(
            ca().with_trusted_subtrees([TrustedSubtree::new(1, 0, 8, &first).unwrap()])
                .unwrap(),
        ),
        hash(
            ca().with_trusted_subtrees([TrustedSubtree::new(1, 0, 8, &second).unwrap()])
                .unwrap(),
        ),
        hash(
            ca().with_trusted_subtrees([TrustedSubtree::new(2, 0, 8, &first).unwrap()])
                .unwrap(),
        ),
    ];

    for (i, a) in hashes.iter().enumerate() {
        for b in &hashes[..i] {
            assert_ne!(a, b);
        }
    }
    assert_eq!(hashes[0], hash(ca()));
}

/// The fixtures agree with each other, and with what `README.md` says of them.
#[test]
fn fixtures_are_consistent() {
    let config = include_str!("../data/mtc/config.json");

    // The certificates are for the key of the test server.
    let server_key = include_str!("../../../test-ca/ecdsa-p256/end.spki.pem")
        .lines()
        .filter(|line| !line.starts_with("-----"))
        .collect::<String>();
    assert!(config.contains(&format!("\"PublicKey\": \"{server_key}\"")));

    // The trust anchor IDs of the cosigners, in the order of `witnesses()`.
    for (witness, id) in witnesses().iter().zip([
        "32473.2.1",
        "32473.2.2",
        "32473.2.3",
        "32473.2.4",
        "66000.1",
    ]) {
        assert_eq!(witness.id(), &id.parse::<TrustAnchorId>().unwrap());
        assert!(config.contains(&format!("\"CosignerID\": \"{id}\"")));
    }
    assert_eq!(
        issuing_ca(CosignerPolicy::ca_only())
            .id()
            .to_string(),
        CA_ID
    );
}

fn verify(
    verifier: &WebPkiServerVerifier,
    certificate: CertificateDer<'static>,
    name: &'static str,
) -> Result<Option<UnixTime>, Error> {
    verify_at(verifier, certificate, name, UnixTime::now())
}

fn verify_at(
    verifier: &WebPkiServerVerifier,
    certificate: CertificateDer<'static>,
    name: &'static str,
    now: UnixTime,
) -> Result<Option<UnixTime>, Error> {
    let identity = Identity::from_cert_chain(vec![certificate]).unwrap();
    verifier
        .verify_identity(&ServerIdentity::new(&identity, &server_name(name), now))
        .map(|verified| verified.expiry)
}

/// `certificate` with one more signature at the end of its proof, by a cosigner that is not
/// one of the fixtures'.
fn with_unknown_cosignature(
    certificate: &CertificateDer<'_>,
    signature: &[u8],
) -> CertificateDer<'static> {
    // Certificate ::= SEQUENCE { tbsCertificate, signatureAlgorithm, signatureValue }
    let (_, fields, _) = der_element(certificate);
    let (tbs, _, rest) = der_element(fields);
    let (algorithm, _, rest) = der_element(rest);
    // A bit string starts with its count of unused bits.
    let (_, proof, _) = der_element(rest);
    let proof = &proof[1..];

    // An MTCProof (Section 6.2 of the draft): `extensions<0..2^16-1>`, `start` and `end` of
    // six bytes each, `inclusion_proof<0..2^16-1>`, and `signatures<0..2^24-1>`.
    let length = |at: usize| usize::from(u16::from_be_bytes([proof[at], proof[at + 1]]));
    let inclusion_proof = 2 + length(0) + 12;
    let (before, signatures) = proof.split_at(inclusion_proof + 2 + length(inclusion_proof));

    // The ID 32473.4.5.6. It is longer than the IDs of the fixtures' cosigners, so it sorts
    // after them.
    let mut signatures = signatures[3..].to_vec();
    signatures.extend([6, 0x81, 0xfd, 0x59, 4, 5, 6]);
    signatures.extend(
        u16::try_from(signature.len())
            .unwrap()
            .to_be_bytes(),
    );
    signatures.extend(signature);

    let mut proof = vec![0];
    proof.extend(before);
    proof.extend(
        &u32::try_from(signatures.len())
            .unwrap()
            .to_be_bytes()[1..],
    );
    proof.extend(signatures);

    let fields = [tbs, algorithm, &der(0x03, &proof)].concat();
    CertificateDer::from(der(0x30, &fields))
}

/// The DER element at the start of `der`, its contents, and what follows it.
fn der_element(der: &[u8]) -> (&[u8], &[u8], &[u8]) {
    let (header, length) = match der[1] {
        short @ ..0x80 => (2, usize::from(short)),
        long => {
            let header = 2 + usize::from(long & 0x7f);
            let length = der[2..header]
                .iter()
                .fold(0, |length, byte| (length << 8) | usize::from(*byte));
            (header, length)
        }
    };

    let (element, rest) = der.split_at(header + length);
    (element, &element[header..], rest)
}

/// The DER element with `tag` and `contents`.
fn der(tag: u8, contents: &[u8]) -> Vec<u8> {
    let mut der = vec![tag];
    match u8::try_from(contents.len()) {
        Ok(short @ ..0x80) => der.push(short),
        _ => {
            let length = contents.len().to_be_bytes();
            let length = &length[length
                .iter()
                .take_while(|byte| **byte == 0)
                .count()..];
            der.push(0x80 | u8::try_from(length.len()).unwrap());
            der.extend(length);
        }
    }

    der.extend(contents);
    der
}

/// A verifier that trusts `ca` and nothing else.
fn verifier_for(ca: MerkleTreeCa) -> WebPkiServerVerifier {
    webpki_server_verifier_builder(RootCertStore::empty().into(), &PROVIDER)
        .with_merkle_tree_cas([ca])
        .build()
        .unwrap()
}

/// The certification authority that issued the fixtures.
fn issuing_ca(policy: CosignerPolicy) -> MerkleTreeCa {
    MerkleTreeCa::new(ca_cosigner(), policy).unwrap()
}

fn ca_cosigner() -> Cosigner {
    Cosigner::new(
        CA_ID.parse().unwrap(),
        provider::ML_DSA_44,
        spki!("ca.spki.pem"),
    )
    .unwrap()
}

/// The five other cosigners of the fixtures.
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

/// The two landmark subtrees of the fixtures' log: `[0, 8)` and `[8, 13)` of log 1.
fn landmark_subtrees() -> [TrustedSubtree; 2] {
    let [first, second] = LANDMARK_SUBTREE_HASHES;
    [
        TrustedSubtree::new(1, 0, 8, &first).unwrap(),
        TrustedSubtree::new(1, 8, 13, &second).unwrap(),
    ]
}

macro_rules! cert {
    ($name:literal) => {
        CertificateDer::from_pem_slice(include_bytes!(concat!("../data/mtc/", $name))).unwrap()
    };
}
use cert;

macro_rules! spki {
    ($name:literal) => {
        SubjectPublicKeyInfoDer::from_pem_slice(include_bytes!(concat!("../data/mtc/", $name)))
            .unwrap()
    };
}
use spki;

/// The ID of the certification authority that issued the fixtures.
const CA_ID: &str = "32473.1";

/// The hashes of the subtrees `[0, 8)` and `[8, 13)` of the fixtures' log, as the tool that
/// issued them printed them:
/// `6u1I042rWNEMEYRAQ76h6wsw99zb2lXgJavZhNZwLnQ=` and
/// `DkWm/lGc2hFVYlVWkJc5u/CqEwiq3HEsWP8Gxh2GQWE=`.
const LANDMARK_SUBTREE_HASHES: [[u8; 32]; 2] = [
    [
        0xea, 0xed, 0x48, 0xd3, 0x8d, 0xab, 0x58, 0xd1, 0x0c, 0x11, 0x84, 0x40, 0x43, 0xbe, 0xa1,
        0xeb, 0x0b, 0x30, 0xf7, 0xdc, 0xdb, 0xda, 0x55, 0xe0, 0x25, 0xab, 0xd9, 0x84, 0xd6, 0x70,
        0x2e, 0x74,
    ],
    [
        0x0e, 0x45, 0xa6, 0xfe, 0x51, 0x9c, 0xda, 0x11, 0x55, 0x62, 0x55, 0x56, 0x90, 0x97, 0x39,
        0xbb, 0xf0, 0xaa, 0x13, 0x08, 0xaa, 0xdc, 0x71, 0x2c, 0x58, 0xff, 0x06, 0xc6, 0x1d, 0x86,
        0x41, 0x61,
    ],
];

const PROVIDER: CryptoProvider = provider::DEFAULT_PROVIDER;
