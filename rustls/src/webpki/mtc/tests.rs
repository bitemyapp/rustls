//! Tests of the procedure of Section 7.2 of draft-ietf-plants-merkle-tree-certs-09, one step
//! at a time.
//!
//! The issuance log, its entries and what its cosigners sign are built here from the draft,
//! without the code under test. Signatures are made with a stand-in for a signature scheme.

use alloc::vec::Vec;
use std::{format, vec};

use pki_types::{
    AlgorithmIdentifier, InvalidSignature, SignatureVerificationAlgorithm, SubjectPublicKeyInfoDer,
};

use super::proof::tests::encode as encode_proof;
use super::tree::tests::ReferenceTree;
use super::verify::{ProofVerifier, Rejected};
use super::*;
use crate::crypto::test_provider::SHA256;

#[test]
fn accepts_every_entry_of_every_subtree() {
    let world = World::new();
    let ca = world.ca(CosignerPolicy::ca_only());

    for end in 0..=LOG_SIZE {
        for start in 0..end {
            if Subtree::new(start as u64, end as u64).is_none() {
                continue;
            }

            for index in start..end {
                let certificate = world.certificate(index);
                let proof = world.proof(index, start, end, &[&world.ca_signer]);
                assert_eq!(
                    ca.verify_proof(SHA256, &certificate.tbs(), &proof),
                    Ok(()),
                    "entry {index} of [{start}, {end})"
                );

                // The proof is for this entry alone.
                let other = world.certificate((index + 1) % LOG_SIZE);
                assert!(
                    ca.verify_proof(SHA256, &other.tbs(), &proof)
                        .is_err()
                );
            }
        }
    }
}

/// Step 1.
#[test]
fn rejects_what_is_not_a_merkle_tree_certificate() {
    let world = World::new();
    let ca = world.ca(CosignerPolicy::ca_only());
    let proof = world.proof(5, 4, 6, &[&world.ca_signer]);
    let certificate = world.certificate(5);

    // `id-alg-mtcProof` with parameters, and other algorithms.
    for signature_algorithm in [
        [MTC_PROOF_ALGORITHM, &[0x05, 0x00]].concat(),
        MTC_PROOF_ALGORITHM[..9].to_vec(),
        vec![0x06, 0x03, 0x2b, 0x65, 0x70],
        vec![],
    ] {
        let certificate = Certificate {
            signature_algorithm,
            ..certificate.clone()
        };
        assert_eq!(
            ca.verify_proof(SHA256, &certificate.tbs(), &proof),
            Err(Rejected::SignatureAlgorithm)
        );
    }

    // Not a `TBSCertificate`.
    let tbs = certificate.tbs();
    for bad in [
        &[][..],
        &tbs[..tbs.len() - 1],
        &[&tbs[..], &[0]].concat(),
        &tlv(SEQUENCE, &[]),
        &tlv(0x31, &tbs[4..]),
    ] {
        assert_eq!(
            ca.verify_proof(SHA256, bad, &proof),
            Err(Rejected::Certificate)
        );
    }
}

/// Step 2.
#[test]
fn rejects_a_malformed_proof() {
    let world = World::new();
    let ca = world.ca(CosignerPolicy::ca_only());
    let tbs = world.certificate(5).tbs();
    let proof = world.proof(5, 4, 6, &[&world.ca_signer]);
    assert_eq!(ca.verify_proof(SHA256, &tbs, &proof), Ok(()));

    assert_eq!(ca.verify_proof(SHA256, &tbs, &[]), Err(Rejected::Proof));
    assert_eq!(
        ca.verify_proof(SHA256, &tbs, &proof[..proof.len() - 1]),
        Err(Rejected::Proof)
    );
    assert_eq!(
        ca.verify_proof(SHA256, &tbs, &[&proof[..], &[0]].concat()),
        Err(Rejected::Proof)
    );

    // Valid signatures, out of order.
    let witness = &world.witnesses[0];
    let signed = world.signed_subtree(4, 6);
    let cosignatures = [
        (witness.id_bytes(), witness.sign(&signed)),
        (world.ca_signer.id_bytes(), world.ca_signer.sign(&signed)),
    ];
    let unordered = encode_proof(
        &[],
        4,
        6,
        &world.inclusion_proof(5, 4, 6),
        &cosignatures
            .iter()
            .map(|(id, signature)| (id.as_slice(), signature.as_slice()))
            .collect::<Vec<_>>(),
    );
    assert_eq!(
        ca.verify_proof(SHA256, &tbs, &unordered),
        Err(Rejected::CosignatureOrder)
    );

    // The same cosignature twice.
    let ca_cosignature = (world.ca_signer.id_bytes(), world.ca_signer.sign(&signed));
    let twice = encode_proof(
        &[],
        4,
        6,
        &world.inclusion_proof(5, 4, 6),
        &[
            (&ca_cosignature.0, &ca_cosignature.1),
            (&ca_cosignature.0, &ca_cosignature.1),
        ],
    );
    assert_eq!(
        ca.verify_proof(SHA256, &tbs, &twice),
        Err(Rejected::CosignatureOrder)
    );
}

/// Step 3.
#[test]
fn rejects_serial_numbers_that_are_not_canonical() {
    let world = World::new();
    let ca = world.ca(CosignerPolicy::ca_only());
    let proof = world.proof(5, 4, 6, &[&world.ca_signer]);
    let certificate = world.certificate(5);
    assert_eq!(certificate.serial, [0x03, 0, 0, 0, 0, 0, 0x05]);

    for serial in [
        // The same number, with a zero in front.
        vec![0x00, 0x03, 0, 0, 0, 0, 0, 0x05],
        // The same low 64 bits, above 2^64.
        vec![0x01, 0x00, 0x03, 0, 0, 0, 0, 0, 0x05],
        // Negative.
        vec![0x83, 0, 0, 0, 0, 0, 0x05],
        vec![0xff, 0x03, 0, 0, 0, 0, 0, 0x05],
        vec![],
    ] {
        let certificate = Certificate {
            serial,
            ..certificate.clone()
        };
        assert_eq!(
            ca.verify_proof(SHA256, &certificate.tbs(), &proof),
            Err(Rejected::SerialNumber)
        );
    }
}

/// Step 4.
#[test]
fn rejects_revoked_serial_numbers() {
    let world = World::new();
    let serial = world.serial(5);
    let proof = world.proof(5, 4, 6, &[&world.ca_signer]);
    let tbs = world.certificate(5).tbs();

    for (revoked, expected) in [
        (serial..=serial, Err(Rejected::Revoked)),
        (0..=serial, Err(Rejected::Revoked)),
        (serial..=u64::MAX, Err(Rejected::Revoked)),
        (0..=u64::MAX, Err(Rejected::Revoked)),
        (0..=serial - 1, Ok(())),
        (serial + 1..=u64::MAX, Ok(())),
    ] {
        let ca = world
            .ca(CosignerPolicy::ca_only())
            .with_revoked_serial_numbers([0..=3, revoked.clone()])
            .unwrap();
        assert_eq!(
            ca.verify_proof(SHA256, &tbs, &proof),
            expected,
            "{revoked:?}"
        );
    }

    for (serials, expected) in [
        (serial..=serial, Ok(())),
        (MIN_SERIAL..=serial, Ok(())),
        (serial..=u64::MAX, Ok(())),
        (MIN_SERIAL..=serial - 1, Err(Rejected::Revoked)),
        (serial + 1..=u64::MAX, Err(Rejected::Revoked)),
    ] {
        let ca = world
            .ca(CosignerPolicy::ca_only())
            .with_serial_numbers(serials.clone())
            .unwrap();
        assert_eq!(
            ca.verify_proof(SHA256, &tbs, &proof),
            expected,
            "{serials:?}"
        );
    }

    // A revoked certificate is refused even when its subtree is trusted.
    let ca = world
        .ca(CosignerPolicy::ca_only())
        .with_trusted_subtrees([world.trusted_subtree(4, 6)])
        .unwrap()
        .with_revoked_serial_numbers(Some(serial..=serial))
        .unwrap();
    assert_eq!(
        ca.verify_proof(SHA256, &tbs, &world.proof(5, 4, 6, &[])),
        Err(Rejected::Revoked)
    );
}

/// Step 5.
#[test]
fn rejects_log_number_zero() {
    let mut world = World::new();
    world.log_number = 0;
    let proof = world.proof(5, 4, 6, &[&world.ca_signer]);
    let tbs = world.certificate(5).tbs();
    assert_eq!(world.serial(5), 5);

    // No configuration accepts a serial number below 2^48, so the certificate is revoked
    // before its log number is looked at.
    let ca = world.ca(CosignerPolicy::ca_only());
    assert_eq!(
        ca.verify_proof(SHA256, &tbs, &proof),
        Err(Rejected::Revoked)
    );
    assert_eq!(
        ca.clone()
            .with_serial_numbers(0..=u64::MAX)
            .unwrap_err(),
        MerkleTreeConfigError::InvalidSerialRange
    );

    // The procedure refuses log number zero by itself.
    let unchecked = MerkleTreeCa {
        serials: 0..=u64::MAX,
        ..ca
    };
    assert_eq!(
        unchecked.verify_proof(SHA256, &tbs, &proof),
        Err(Rejected::LogNumber)
    );
}

/// Step 6.
#[test]
fn rejects_certificates_of_another_issuer() {
    let world = World::new();
    let proof = world.proof(5, 4, 6, &[&world.ca_signer]);
    let tbs = world.certificate(5).tbs();

    // The same key and the same log, under another ID.
    let other = MerkleTreeCa::new(
        Signer {
            id: "32473.11",
            key: world.ca_signer.key,
        }
        .cosigner(),
        CosignerPolicy::ca_only(),
    )
    .unwrap();
    assert_eq!(
        other.verify_proof(SHA256, &tbs, &proof),
        Err(Rejected::Issuer)
    );
}

/// Steps 7 to 9: the proof covers every field of the certificate.
#[test]
fn rejects_a_certificate_that_differs_from_its_entry() {
    let world = World::new();
    let certificate = world.certificate(5);
    let signed = world.proof(5, 4, 6, &[&world.ca_signer]);
    let unsigned = world.proof(5, 4, 6, &[]);

    let ca = world.ca(CosignerPolicy::ca_only());
    let trusting = world
        .ca(CosignerPolicy::ca_only())
        .with_trusted_subtrees([world.trusted_subtree(4, 6)])
        .unwrap();
    assert_eq!(ca.verify_proof(SHA256, &certificate.tbs(), &signed), Ok(()));
    assert_eq!(
        trusting.verify_proof(SHA256, &certificate.tbs(), &unsigned),
        Ok(())
    );

    let mut public_key = certificate.public_key.clone();
    public_key[0] ^= 1;
    let changed = [
        // No version, which stands for version 1.
        Certificate {
            version: vec![],
            ..certificate.clone()
        },
        // Version 2.
        Certificate {
            version: vec![0xa0, 0x03, 0x02, 0x01, 0x01],
            ..certificate.clone()
        },
        Certificate {
            validity: tlv(
                SEQUENCE,
                &[utc_time(b"200101000000Z"), utc_time(b"500101000000Z")].concat(),
            ),
            ..certificate.clone()
        },
        Certificate {
            subject: world.certificate(4).subject,
            ..certificate.clone()
        },
        Certificate {
            public_key,
            ..certificate.clone()
        },
        // The same key bytes, as a key of another kind.
        Certificate {
            public_key_algorithm: tlv(SEQUENCE, &[0x06, 0x03, 0x2a, 0x03, 0x07]),
            ..certificate.clone()
        },
        // Other extensions, and none.
        Certificate {
            rest: tlv(
                0xa3,
                &tlv(SEQUENCE, &tlv(SEQUENCE, &[0x06, 0x03, 0x55, 0x1d, 0x13])),
            ),
            ..certificate.clone()
        },
        Certificate {
            rest: vec![],
            ..certificate.clone()
        },
        // The entry before this one, and the entry at the same place in the next log.
        Certificate {
            serial: serial_contents(world.serial(4)),
            ..certificate.clone()
        },
        Certificate {
            serial: serial_contents(world.serial(5) + (1 << 48)),
            ..certificate.clone()
        },
    ];

    for (i, changed) in changed.iter().enumerate() {
        assert_ne!(changed.tbs(), certificate.tbs(), "{i}");
        assert_eq!(
            ca.verify_proof(SHA256, &changed.tbs(), &signed),
            Err(Rejected::CaCosignature),
            "{i}"
        );
    }

    // With a trusted subtree, the same changes show as another hash for the subtree. The
    // subtree is not trusted for the next log, where a signature is asked for.
    let next_log = changed.len() - 1;
    for (i, changed) in changed.iter().enumerate() {
        let expected = match i == next_log {
            true => Rejected::CaCosignature,
            false => Rejected::TrustedSubtree,
        };
        assert_eq!(
            trusting.verify_proof(SHA256, &changed.tbs(), &unsigned),
            Err(expected),
            "{i}"
        );
    }

    // The log entry extensions of the proof are part of the entry.
    let extended = encode_proof(&[(7, b"data")], 4, 6, &world.inclusion_proof(5, 4, 6), &[]);
    assert_eq!(
        trusting.verify_proof(SHA256, &certificate.tbs(), &extended),
        Err(Rejected::TrustedSubtree)
    );
}

/// Steps 7 to 9, for a log entry with extensions.
#[test]
fn accepts_log_entry_extensions() {
    let mut world = World::new();
    world.extensions = vec![(0x0102, b"first".to_vec()), (0xff00, vec![])];
    let ca = world.ca(CosignerPolicy::ca_only());

    let tbs = world.certificate(5).tbs();
    let proof = world.proof(5, 4, 6, &[&world.ca_signer]);
    assert_eq!(ca.verify_proof(SHA256, &tbs, &proof), Ok(()));

    // The same proof with its extensions out of order, and without them.
    let signed = world.signed_subtree(4, 6);
    let cosignature = (world.ca_signer.id_bytes(), world.ca_signer.sign(&signed));
    for (extensions, expected) in [
        (
            vec![(0xff00, &b""[..]), (0x0102, b"first")],
            Rejected::ExtensionOrder,
        ),
        (vec![], Rejected::CaCosignature),
        (vec![(0x0102, &b"first"[..])], Rejected::CaCosignature),
    ] {
        let proof = encode_proof(
            &extensions,
            4,
            6,
            &world.inclusion_proof(5, 4, 6),
            &[(&cosignature.0, &cosignature.1)],
        );
        assert_eq!(ca.verify_proof(SHA256, &tbs, &proof), Err(expected));
    }
}

/// Step 10.
#[test]
fn rejects_a_proof_that_does_not_fit_its_subtree() {
    let world = World::new();
    let ca = world.ca(CosignerPolicy::ca_only());
    let tbs = world.certificate(5).tbs();
    let path = world.inclusion_proof(5, 4, 6);
    let signed = world.signed_subtree(4, 6);
    let cosignature = (world.ca_signer.id_bytes(), world.ca_signer.sign(&signed));

    for (start, end, path) in [
        // Not valid subtrees.
        (5, 7, &path[..]),
        (3, 6, &path),
        (6, 4, &path),
        // Valid subtrees that do not hold entry 5.
        (5, 5, &[][..]),
        (6, 8, &path),
        (0, 4, &path),
        (4, 5, &[]),
        // The subtree of the proof, with a proof that is too long, too short, or not a
        // whole number of hashes.
        (4, 6, &[&path[..], &path].concat()),
        (4, 6, &[]),
        (4, 6, &path[..31]),
        (4, 6, &[&path[..], &[0]].concat()),
        // A larger subtree, which takes a longer proof.
        (0, 8, &path),
    ] {
        let proof = encode_proof(&[], start, end, path, &[(&cosignature.0, &cosignature.1)]);
        assert_eq!(
            ca.verify_proof(SHA256, &tbs, &proof),
            Err(Rejected::InclusionProof),
            "[{start}, {end}) with {} bytes",
            path.len()
        );
    }
}

/// Step 11.
#[test]
fn trusted_subtrees_take_the_place_of_signatures() {
    let world = World::new();
    let tbs = world.certificate(5).tbs();
    let other_hash = world.subtree_hash(8, LOG_SIZE);

    let trusting = world
        .ca(CosignerPolicy::quorum(world.witness_cosigners(), 3).unwrap())
        .with_trusted_subtrees([world.trusted_subtree(0, 8)])
        .unwrap();

    // No signature is needed for a trusted subtree, and none is looked at.
    assert_eq!(
        trusting.verify_proof(SHA256, &tbs, &world.proof(5, 0, 8, &[])),
        Ok(())
    );
    let bad_signature = encode_proof(
        &[],
        0,
        8,
        &world.inclusion_proof(5, 0, 8),
        &[(&world.ca_signer.id_bytes(), b"not a signature")],
    );
    assert_eq!(trusting.verify_proof(SHA256, &tbs, &bad_signature), Ok(()));

    // Another subtree with the same entry is not trusted.
    assert_eq!(
        trusting.verify_proof(SHA256, &tbs, &world.proof(5, 4, 6, &[])),
        Err(Rejected::CaCosignature)
    );
    assert_eq!(
        trusting.verify_proof(SHA256, &tbs, &world.proof(5, 4, 6, &[&world.ca_signer])),
        Err(Rejected::Quorum)
    );

    // A trusted subtree with another hash: no signature makes up for it.
    let mistaken = world
        .ca(CosignerPolicy::ca_only())
        .with_trusted_subtrees([TrustedSubtree::new(world.log_number, 0, 8, &other_hash).unwrap()])
        .unwrap();
    assert_eq!(
        mistaken.verify_proof(SHA256, &tbs, &world.proof(5, 0, 8, &[&world.ca_signer])),
        Err(Rejected::TrustedSubtree)
    );
    assert_eq!(
        mistaken.verify_proof(SHA256, &tbs, &world.proof(5, 4, 6, &[&world.ca_signer])),
        Ok(())
    );

    // The same entries of another log are not trusted.
    let other_log = world
        .ca(CosignerPolicy::ca_only())
        .with_trusted_subtrees([TrustedSubtree::new(
            world.log_number + 1,
            0,
            8,
            &world.subtree_hash(0, 8),
        )
        .unwrap()])
        .unwrap();
    assert_eq!(
        other_log.verify_proof(SHA256, &tbs, &world.proof(5, 0, 8, &[])),
        Err(Rejected::CaCosignature)
    );
}

/// Step 12: the certification authority's signature.
#[test]
fn requires_the_signature_of_the_ca() {
    let world = World::new();
    let ca = world.ca(CosignerPolicy::ca_only());
    let tbs = world.certificate(5).tbs();
    let path = world.inclusion_proof(5, 4, 6);
    let ca_id = world.ca_signer.id_bytes();
    let hash = world.subtree_hash(4, 6);

    let with_ca_signature = |message: &[u8]| {
        let signature = world.ca_signer.sign(message);
        encode_proof(&[], 4, 6, &path, &[(&ca_id, &signature)])
    };

    // What the certification authority has to sign.
    let ca_name = world.ca_signer.id;
    let log = world.log_number;
    assert_eq!(
        ca.verify_proof(
            SHA256,
            &tbs,
            &with_ca_signature(&cosigned_subtree(ca_name, ca_name, log, 0, 4, 6, &hash))
        ),
        Ok(())
    );

    for (what, message) in [
        (
            "another cosigner's name",
            cosigned_subtree("32473.2.1", ca_name, log, 0, 4, 6, &hash),
        ),
        (
            "another log",
            cosigned_subtree(ca_name, ca_name, log + 1, 0, 4, 6, &hash),
        ),
        (
            "another certification authority's log",
            cosigned_subtree(ca_name, "32473.11", log, 0, 4, 6, &hash),
        ),
        (
            "a timestamp",
            cosigned_subtree(ca_name, ca_name, log, 1, 4, 6, &hash),
        ),
        (
            "another subtree",
            cosigned_subtree(ca_name, ca_name, log, 0, 4, 8, &hash),
        ),
        (
            "another subtree",
            cosigned_subtree(ca_name, ca_name, log, 0, 0, 6, &hash),
        ),
        (
            "another hash",
            cosigned_subtree(ca_name, ca_name, log, 0, 4, 6, &world.subtree_hash(0, 8)),
        ),
        ("the hash alone", hash.clone()),
        ("the certificate", tbs.clone()),
    ] {
        assert_eq!(
            ca.verify_proof(SHA256, &tbs, &with_ca_signature(&message)),
            Err(Rejected::CaCosignature),
            "{what}"
        );
    }

    // No signature, an empty one, and signatures of the right message by other keys, whether
    // under their own ID or the certification authority's.
    let signed = world.signed_subtree(4, 6);
    let witness = &world.witnesses[0];
    for cosignatures in [
        vec![],
        vec![(ca_id.clone(), vec![])],
        vec![(witness.id_bytes(), witness.sign(&signed))],
        vec![(ca_id.clone(), witness.sign(&signed))],
    ] {
        let proof = encode_proof(
            &[],
            4,
            6,
            &path,
            &cosignatures
                .iter()
                .map(|(id, signature)| (id.as_slice(), signature.as_slice()))
                .collect::<Vec<_>>(),
        );
        assert_eq!(
            ca.verify_proof(SHA256, &tbs, &proof),
            Err(Rejected::CaCosignature)
        );
    }
}

/// Step 12: the other cosigners.
#[test]
fn requires_a_quorum_of_witnesses() {
    let world = World::new();
    let tbs = world.certificate(5).tbs();
    let [first, second, third] = &world.witnesses;
    let ca_signer = &world.ca_signer;

    // A cosigner the policy does not know, and one whose signature is not valid.
    let stranger = Signer {
        id: "32473.7",
        key: b"stranger".to_vec(),
    };
    let forger = Signer {
        key: b"not the second witness".to_vec(),
        ..second.clone()
    };

    for (required, signers, expected) in [
        (1, vec![ca_signer], Err(Rejected::Quorum)),
        (1, vec![ca_signer, first], Ok(())),
        (1, vec![ca_signer, third], Ok(())),
        (1, vec![ca_signer, first, second, third], Ok(())),
        (2, vec![ca_signer, first], Err(Rejected::Quorum)),
        (2, vec![ca_signer, first, third], Ok(())),
        (2, vec![ca_signer, second, third], Ok(())),
        (3, vec![ca_signer, first, third], Err(Rejected::Quorum)),
        (3, vec![ca_signer, first, second, third], Ok(())),
        // The certification authority's signature is needed whatever else there is.
        (1, vec![first, second, third], Err(Rejected::CaCosignature)),
        (3, vec![first, second, third], Err(Rejected::CaCosignature)),
        // Cosigners that the policy does not know are ignored.
        (1, vec![ca_signer, &stranger], Err(Rejected::Quorum)),
        (1, vec![ca_signer, &stranger, first], Ok(())),
        (2, vec![ca_signer, &stranger, first], Err(Rejected::Quorum)),
        // A signature that is not valid does not count, and does no harm.
        (1, vec![ca_signer, &forger], Err(Rejected::Quorum)),
        (1, vec![ca_signer, &forger, third], Ok(())),
        (2, vec![ca_signer, first, &forger], Err(Rejected::Quorum)),
        (2, vec![ca_signer, first, &forger, third], Ok(())),
    ] {
        let ca = world.ca(CosignerPolicy::quorum(world.witness_cosigners(), required).unwrap());
        let names = signers
            .iter()
            .map(|signer| signer.id)
            .collect::<Vec<_>>();
        assert_eq!(
            ca.verify_proof(SHA256, &tbs, &world.proof(5, 4, 6, &signers)),
            expected,
            "{required} of three, signed by {names:?}"
        );
    }

    // The certification authority's own signature does not count as a witness's, when a
    // policy for another certification authority names its cosigner as a witness.
    let policy = CosignerPolicy::quorum([first.cosigner()], 1).unwrap();
    assert_eq!(
        world
            .ca(policy)
            .verify_proof(SHA256, &tbs, &world.proof(5, 4, 6, &[ca_signer])),
        Err(Rejected::Quorum)
    );
}

/// A proof holds for its certificate bit for bit, and only as it is.
#[test]
fn rejects_every_change_of_one_bit() {
    let world = World::new();
    let tbs = world.certificate(5).tbs();

    // A proof that every cosigner of the policy has to have signed, and one without
    // signatures for a trusted subtree.
    let [first, second, third] = &world.witnesses;
    let signed = world.proof(5, 4, 6, &[&world.ca_signer, first, second, third]);
    let needs_signatures = world.ca(CosignerPolicy::quorum(world.witness_cosigners(), 3).unwrap());
    let unsigned = world.proof(5, 0, 8, &[]);
    let trusts_subtree = world
        .ca(CosignerPolicy::ca_only())
        .with_trusted_subtrees([world.trusted_subtree(0, 8)])
        .unwrap();

    for (ca, proof) in [(&needs_signatures, &signed), (&trusts_subtree, &unsigned)] {
        assert_eq!(ca.verify_proof(SHA256, &tbs, proof), Ok(()));

        for bit in 0..tbs.len() * 8 {
            let mut changed = tbs.clone();
            changed[bit / 8] ^= 1 << (bit % 8);
            assert!(
                ca.verify_proof(SHA256, &changed, proof)
                    .is_err(),
                "bit {bit} of the certificate"
            );
        }

        for bit in 0..proof.len() * 8 {
            let mut changed = proof.clone();
            changed[bit / 8] ^= 1 << (bit % 8);
            assert!(
                ca.verify_proof(SHA256, &tbs, &changed)
                    .is_err(),
                "bit {bit} of the proof"
            );
        }

        for len in 0..tbs.len() {
            assert!(
                ca.verify_proof(SHA256, &tbs[..len], proof)
                    .is_err()
            );
        }
        for len in 0..proof.len() {
            assert!(
                ca.verify_proof(SHA256, &tbs, &proof[..len])
                    .is_err()
            );
        }
    }
}

/// Section 6.2: a serial number is `(log_number << 48) | index`.
#[test]
fn serial_numbers_name_a_log_and_an_entry() {
    for (serial, log_number, entry_index) in [
        (0, 0, 0),
        ((1 << 48) - 1, 0, (1 << 48) - 1),
        (1 << 48, 1, 0),
        ((1 << 48) | 5, 1, 5),
        (0xabcd_0123_4567_89ab, 0xabcd, 0x0123_4567_89ab),
        (0xffff << 48, 0xffff, 0),
        (u64::MAX, 0xffff, (1 << 48) - 1),
    ] {
        assert_eq!(index::log_number(serial), log_number, "{serial:#x}");
        assert_eq!(index::entry_index(serial), entry_index, "{serial:#x}");
    }
}

/// Appendix B.1: a node has its sibling on the left if it is a right child, and on the right
/// if it is a left child and not the last node of its level.
#[test]
fn siblings_are_where_the_tree_has_them() {
    for last in 0..40u64 {
        for node in 0..=last {
            let on_left = node % 2 == 1;
            let on_right = node % 2 == 0 && node != last;
            assert_eq!(index::sibling_on_left(node), on_left, "{node} of {last}");
            assert_eq!(
                index::sibling_on_right(node, last),
                on_right,
                "{node} of {last}"
            );
        }
    }

    for (node, last, on_left, on_right) in [
        (u64::MAX, u64::MAX, true, false),
        (u64::MAX - 1, u64::MAX, false, true),
        (u64::MAX - 1, u64::MAX - 1, false, false),
        (0, u64::MAX, false, true),
        (1 << 63, 1 << 63, false, false),
        (1 << 63, (1 << 63) + 1, false, true),
    ] {
        assert_eq!(index::sibling_on_left(node), on_left, "{node} of {last}");
        assert_eq!(
            index::sibling_on_right(node, last),
            on_right,
            "{node} of {last}"
        );
    }
}

/// What a path builder asks of the proof verifier.
#[test]
fn proof_verifier_stands_in_for_the_key_of_its_ca_only() {
    let world = World::new();
    let ca = world.ca(CosignerPolicy::ca_only());
    let tbs = world.certificate(5).tbs();
    let proof = world.proof(5, 4, 6, &[&world.ca_signer]);

    let verifier = ProofVerifier {
        ca: &ca,
        hash: LogHash(SHA256),
    };
    assert_eq!(verifier.signature_alg_id().as_ref(), MTC_PROOF_ALGORITHM);
    assert_eq!(
        verifier.public_key_alg_id().as_ref(),
        STAND_IN_KEY_ALGORITHM
    );
    assert_eq!(format!("{:?}", verifier.hash), "LogHash(SHA256)");

    assert!(
        verifier
            .verify_signature(&world.ca_signer.key, &tbs, &proof)
            .is_ok()
    );
    assert!(
        verifier
            .verify_signature(&world.witnesses[0].key, &tbs, &proof)
            .is_err()
    );
    assert!(
        verifier
            .verify_signature(&world.ca_signer.key, &tbs, &proof[..proof.len() - 1])
            .is_err()
    );

    // The trust anchor that goes with it.
    let anchor = ca.trust_anchor();
    assert_eq!(
        anchor.subject.as_ref(),
        world.certificate(5).issuer.as_slice()
    );
    let spki = world.ca_signer.spki();
    assert_eq!(anchor.subject_public_key_info.as_ref(), &spki.as_ref()[2..]);
    assert!(anchor.name_constraints.is_none());
}

/// An issuance log, its certification authority and three other cosigners.
struct World {
    ca_signer: Signer,
    witnesses: [Signer; 3],
    log_number: u16,
    /// The log entry extensions of every entry.
    extensions: Vec<(u16, Vec<u8>)>,
}

impl World {
    fn new() -> Self {
        Self {
            ca_signer: Signer {
                id: "32473.1",
                key: b"certification authority".to_vec(),
            },
            witnesses: [
                Signer {
                    id: "32473.2.1",
                    key: b"first witness".to_vec(),
                },
                Signer {
                    id: "32473.2.2",
                    key: b"second witness".to_vec(),
                },
                // An ID that comes before the others in a proof, as it is shorter.
                Signer {
                    id: "66000",
                    key: b"third witness".to_vec(),
                },
            ],
            log_number: 3,
            extensions: Vec::new(),
        }
    }

    fn ca(&self, policy: CosignerPolicy) -> MerkleTreeCa {
        MerkleTreeCa::new(self.ca_signer.cosigner(), policy).unwrap()
    }

    fn witness_cosigners(&self) -> [Cosigner; 3] {
        self.witnesses
            .each_ref()
            .map(Signer::cosigner)
    }

    /// The serial number of the certificate for entry `index` (Section 6.2).
    fn serial(&self, index: usize) -> u64 {
        (u64::from(self.log_number) << 48) | index as u64
    }

    /// The certificate for entry `index` of the log.
    fn certificate(&self, index: usize) -> Certificate {
        let name = format!("server-{index}.example");
        let common_name = tlv(
            SEQUENCE,
            &[
                &[0x06, 0x03, 0x55, 0x04, 0x03][..],
                &tlv(0x0c, name.as_bytes()),
            ]
            .concat(),
        );
        let subject_alt_name = tlv(
            SEQUENCE,
            &[
                &[0x06, 0x03, 0x55, 0x1d, 0x11][..],
                &tlv(0x04, &tlv(SEQUENCE, &tlv(0x82, name.as_bytes()))),
            ]
            .concat(),
        );

        Certificate {
            version: vec![0xa0, 0x03, 0x02, 0x01, 0x02],
            serial: serial_contents(self.serial(index)),
            signature_algorithm: MTC_PROOF_ALGORITHM.to_vec(),
            issuer: tlv(
                0x31,
                &tlv(
                    SEQUENCE,
                    &[
                        // id-rdna-trustAnchorID
                        &[0x06, 0x08, 0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x19, 0x03][..],
                        &tlv(0x0d, &self.ca_signer.id_bytes()),
                    ]
                    .concat(),
                ),
            ),
            validity: tlv(
                SEQUENCE,
                &[utc_time(b"200101000000Z"), utc_time(b"491231235959Z")].concat(),
            ),
            subject: tlv(SEQUENCE, &tlv(0x31, &common_name)),
            public_key_algorithm: tlv(SEQUENCE, &[0x06, 0x03, 0x2b, 0x65, 0x70]),
            public_key: format!("the public key of server {index}").into_bytes(),
            rest: tlv(0xa3, &tlv(SEQUENCE, &subject_alt_name)),
        }
    }

    /// The log: an `MTCLogEntry` for each certificate (Section 5.2.1).
    fn log(&self) -> ReferenceTree<'static> {
        ReferenceTree {
            hash: SHA256,
            entries: (0..LOG_SIZE)
                .map(|index| {
                    self.certificate(index)
                        .log_entry(&self.extensions())
                })
                .collect(),
        }
    }

    fn extensions(&self) -> Vec<(u16, &[u8])> {
        self.extensions
            .iter()
            .map(|(extension_type, data)| (*extension_type, data.as_slice()))
            .collect()
    }

    fn subtree_hash(&self, start: usize, end: usize) -> Vec<u8> {
        self.log().subtree_hash(start, end)
    }

    fn trusted_subtree(&self, start: usize, end: usize) -> TrustedSubtree {
        TrustedSubtree::new(
            self.log_number,
            start as u64,
            end as u64,
            &self.subtree_hash(start, end),
        )
        .unwrap()
    }

    /// The inclusion proof for entry `index` in the subtree `[start, end)`.
    fn inclusion_proof(&self, index: usize, start: usize, end: usize) -> Vec<u8> {
        self.log()
            .inclusion_proof(start, end, index)
            .concat()
    }

    /// What a cosigner of the log signs for the subtree `[start, end)`, but for its own name.
    fn signed_subtree(&self, start: usize, end: usize) -> SignedSubtree {
        SignedSubtree {
            ca: self.ca_signer.id,
            log_number: self.log_number,
            start: start as u64,
            end: end as u64,
            hash: self.subtree_hash(start, end),
        }
    }

    /// The `MTCProof` for entry `index` in the subtree `[start, end)`, signed by `signers`.
    fn proof(&self, index: usize, start: usize, end: usize, signers: &[&Signer]) -> Vec<u8> {
        let signed = self.signed_subtree(start, end);
        let mut cosignatures = signers
            .iter()
            .map(|signer| (signer.id_bytes(), signer.sign(&signed)))
            .collect::<Vec<_>>();
        cosignatures.sort_by(|(a, _), (b, _)| (a.len(), a).cmp(&(b.len(), b)));

        encode_proof(
            &self.extensions(),
            start as u64,
            end as u64,
            &self.inclusion_proof(index, start, end),
            &cosignatures
                .iter()
                .map(|(id, signature)| (id.as_slice(), signature.as_slice()))
                .collect::<Vec<_>>(),
        )
    }
}

/// The parts of a certificate, each as it is encoded.
#[derive(Clone)]
struct Certificate {
    /// The encoding of the `version` field, or nothing.
    version: Vec<u8>,
    /// The contents of the `serialNumber` field.
    serial: Vec<u8>,
    /// The contents of the `signature` field.
    signature_algorithm: Vec<u8>,
    /// The contents of the `issuer` field.
    issuer: Vec<u8>,
    validity: Vec<u8>,
    subject: Vec<u8>,
    /// The `algorithm` field of the `subjectPublicKeyInfo`.
    public_key_algorithm: Vec<u8>,
    public_key: Vec<u8>,
    /// Every field after the `subjectPublicKeyInfo`.
    rest: Vec<u8>,
}

impl Certificate {
    fn subject_public_key_info(&self) -> Vec<u8> {
        let key = tlv(BIT_STRING, &[&[0][..], &self.public_key].concat());
        tlv(SEQUENCE, &[&self.public_key_algorithm[..], &key].concat())
    }

    /// The encoding of the `TBSCertificate`.
    fn tbs(&self) -> Vec<u8> {
        tlv(
            SEQUENCE,
            &[
                &self.version[..],
                &tlv(INTEGER, &self.serial),
                &tlv(SEQUENCE, &self.signature_algorithm),
                &tlv(SEQUENCE, &self.issuer),
                &self.validity,
                &self.subject,
                &self.subject_public_key_info(),
                &self.rest,
            ]
            .concat(),
        )
    }

    /// The `MTCLogEntry` for this certificate (Section 5.2.1): the extensions, the entry type
    /// `tbs_cert_entry`, and the contents of a `TBSCertificateLogEntry`.
    fn log_entry(&self, extensions: &[(u16, &[u8])]) -> Vec<u8> {
        let mut extension_list = Vec::new();
        for (extension_type, data) in extensions {
            extension_list.extend(extension_type.to_be_bytes());
            extension_list.extend((data.len() as u16).to_be_bytes());
            extension_list.extend(*data);
        }

        let public_key_hash = SHA256.hash(&self.subject_public_key_info());
        [
            &(extension_list.len() as u16).to_be_bytes()[..],
            &extension_list,
            &[0x00, 0x01],
            &self.version,
            &tlv(SEQUENCE, &self.issuer),
            &self.validity,
            &self.subject,
            &self.public_key_algorithm,
            &tlv(0x04, public_key_hash.as_ref()),
            &self.rest,
        ]
        .concat()
    }
}

/// A cosigner, with what stands in for its private key.
#[derive(Clone)]
struct Signer {
    /// The cosigner's trust anchor ID, in dotted decimal.
    id: &'static str,
    key: Vec<u8>,
}

impl Signer {
    fn cosigner(&self) -> Cosigner {
        Cosigner::new(self.id.parse().unwrap(), STAND_IN, self.spki()).unwrap()
    }

    fn spki(&self) -> SubjectPublicKeyInfoDer<'static> {
        let key = tlv(BIT_STRING, &[&[0][..], &self.key].concat());
        tlv(
            SEQUENCE,
            &[&tlv(SEQUENCE, STAND_IN_KEY_ALGORITHM)[..], &key].concat(),
        )
        .into()
    }

    fn id_bytes(&self) -> Vec<u8> {
        self.id
            .parse::<TrustAnchorId>()
            .unwrap()
            .as_bytes()
            .to_vec()
    }

    fn sign(&self, message: &(impl Signable + ?Sized)) -> Vec<u8> {
        stand_in_signature(&self.key, &message.message_for(self.id))
    }
}

/// What a signer can be asked to sign.
trait Signable {
    /// The message that the cosigner with the ID `cosigner` signs.
    fn message_for(&self, cosigner: &str) -> Vec<u8>;
}

/// A subtree, which each cosigner signs with its own name in the message.
struct SignedSubtree {
    ca: &'static str,
    log_number: u16,
    start: u64,
    end: u64,
    hash: Vec<u8>,
}

impl Signable for SignedSubtree {
    fn message_for(&self, cosigner: &str) -> Vec<u8> {
        cosigned_subtree(
            cosigner,
            self.ca,
            self.log_number,
            0,
            self.start,
            self.end,
            &self.hash,
        )
    }
}

/// A message that is signed as it is.
impl Signable for Vec<u8> {
    fn message_for(&self, _cosigner: &str) -> Vec<u8> {
        self.clone()
    }
}

impl Signable for [u8] {
    fn message_for(&self, _cosigner: &str) -> Vec<u8> {
        self.to_vec()
    }
}

/// A `CosignedSubtree` (Section 5.3.1), for the cosigner and the certification authority with
/// these IDs in dotted decimal.
fn cosigned_subtree(
    cosigner: &str,
    ca: &str,
    log_number: u16,
    timestamp: u64,
    start: u64,
    end: u64,
    hash: &[u8],
) -> Vec<u8> {
    let cosigner_name = format!("oid/1.3.6.1.4.1.{cosigner}");
    let log_origin = format!("oid/1.3.6.1.4.1.{ca}.0.{log_number}");

    let mut message = b"subtree/v1\n\0".to_vec();
    message.push(cosigner_name.len() as u8);
    message.extend(cosigner_name.as_bytes());
    message.extend(timestamp.to_be_bytes());
    message.push(log_origin.len() as u8);
    message.extend(log_origin.as_bytes());
    message.extend(start.to_be_bytes());
    message.extend(end.to_be_bytes());
    message.extend(hash);
    message
}

/// A stand-in for a signature scheme, in which the public key is also the private key: the
/// signature of a message is the hash of the key and the message.
///
/// It keeps what matters here of a signature scheme: a signature is valid for one key and
/// one message.
#[derive(Debug)]
struct StandInAlgorithm;

impl SignatureVerificationAlgorithm for StandInAlgorithm {
    fn verify_signature(
        &self,
        public_key: &[u8],
        message: &[u8],
        signature: &[u8],
    ) -> Result<(), InvalidSignature> {
        match signature == stand_in_signature(public_key, message) {
            true => Ok(()),
            false => Err(InvalidSignature),
        }
    }

    fn public_key_alg_id(&self) -> AlgorithmIdentifier {
        AlgorithmIdentifier::from_slice(STAND_IN_KEY_ALGORITHM)
    }

    fn signature_alg_id(&self) -> AlgorithmIdentifier {
        AlgorithmIdentifier::from_slice(&[0x06, 0x03, 0x2a, 0x03, 0x05])
    }
}

fn stand_in_signature(key: &[u8], message: &[u8]) -> Vec<u8> {
    let key_len = (key.len() as u64).to_be_bytes();
    SHA256
        .hash(&[&key_len[..], key, message].concat())
        .as_ref()
        .to_vec()
}

/// The encoding of a DER value.
fn tlv(tag: u8, contents: &[u8]) -> Vec<u8> {
    let len = contents.len();
    let mut out = vec![tag];
    match len {
        0..0x80 => out.push(len as u8),
        0x80..0x100 => out.extend([0x81, len as u8]),
        _ => {
            out.push(0x82);
            out.extend((len as u16).to_be_bytes());
        }
    }
    out.extend(contents);
    out
}

fn utc_time(time: &[u8]) -> Vec<u8> {
    tlv(0x17, time)
}

/// The contents of the shortest DER `INTEGER` for `serial`.
fn serial_contents(serial: u64) -> Vec<u8> {
    let bytes = serial.to_be_bytes();
    let unused = bytes
        .iter()
        .take_while(|byte| **byte == 0)
        .count()
        .min(bytes.len() - 1);
    let magnitude = &bytes[unused..];
    match magnitude[0] & 0x80 {
        0 => magnitude.to_vec(),
        _ => [&[0][..], magnitude].concat(),
    }
}

#[test]
fn serial_contents_are_the_shortest() {
    for (serial, contents) in [
        (0, &[0][..]),
        (0x7f, &[0x7f]),
        (0x80, &[0x00, 0x80]),
        (0x0100, &[0x01, 0x00]),
        (
            u64::MAX,
            &[0x00, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff],
        ),
    ] {
        assert_eq!(serial_contents(serial), contents);
        assert_eq!(der::serial_number(contents), Some(serial));
    }
}

static STAND_IN: &dyn SignatureVerificationAlgorithm = &StandInAlgorithm;

/// The contents of the `AlgorithmIdentifier` of a key for [`StandInAlgorithm`].
const STAND_IN_KEY_ALGORITHM: &[u8] = &[0x06, 0x03, 0x2a, 0x03, 0x04];

/// The number of entries in the log of a [`World`].
const LOG_SIZE: usize = 13;

const INTEGER: u8 = 0x02;
const BIT_STRING: u8 = 0x03;
const SEQUENCE: u8 = 0x30;
