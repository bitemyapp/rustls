# Merkle Tree certificates for tests

The certificates in this directory were issued by the demonstration tool of the IETF PLANTS
working group, which is the reference for
[draft-ietf-plants-merkle-tree-certs](https://datatracker.ietf.org/doc/draft-ietf-plants-merkle-tree-certs/).
`tests/api/merkle_tree_certs.rs` checks that rustls accepts and rejects them as that tool's
own verifier does.

They are for one certification authority, `32473.1`, with one issuance log of 14 entries,
log number 1. Every certificate is for the public key of `test-ca/ecdsa-p256/end.key`,
but for the one of entry 13, which is for a certification authority with the public key of
`test-ca/ecdsa-p256/inter.key`.
The keys of the cosigners are test keys, and are in `config.json`.

## Files

| File | What it is |
| --- | --- |
| `config.json` | what the tool was asked to issue |
| `policy.txt` | a relying party's policy for the tool's verifier: the certification authority, two of the five witnesses, and two trusted subtrees |
| `ca.spki.pem` | the public key of the certification authority's cosigner (ML-DSA-44) |
| `witness-*.spki.pem` | the public keys of the five other cosigners |
| `ca_cert.pem` | the certification authority's description of itself (Section 5.5 of the draft); rustls does not read it |
| `cert_<entry>_<n>.pem` | certificate `n` for log entry `entry` |
| `ca.revoked.crl.pem` | a certificate revocation list of the certification authority, which revokes entry 5 |
| `subordinate.end.pem` | a certificate for `testserver.com` that the certification authority of `cert_13_0.pem` issued, signed with ECDSA |

The cosigners:

| ID | Signature scheme | Public key |
| --- | --- | --- |
| `32473.1` | ML-DSA-44 | `ca.spki.pem` |
| `32473.2.1` | ECDSA P-256 with SHA-256 | `witness-ecdsa-p256.spki.pem` |
| `32473.2.2` | ML-DSA-65 | `witness-ml-dsa-65.spki.pem` |
| `32473.2.3` | Ed25519 | `witness-ed25519.spki.pem` |
| `32473.2.4` | ML-DSA-87 | `witness-ml-dsa-87.spki.pem` |
| `66000.1` | ML-DSA-44 | `witness-ml-dsa-44.spki.pem` |

## Certificates

"CA only" is the tool's verdict with its default policy, which asks for the signature of
the certification authority's cosigner. "Policy" is its verdict with `policy.txt`.

| File | Subtree | What is in it | CA only | Policy |
| --- | --- | --- | --- | --- |
| `cert_5_0.pem` | `[4, 6)` | signed by `32473.1` | accepted | rejected |
| `cert_5_1.pem` | `[4, 6)` | signed by `32473.1` and `32473.2.1` | accepted | rejected |
| `cert_5_2.pem` | `[4, 6)` | signed by all six cosigners | accepted | accepted |
| `cert_5_3.pem` | `[4, 6)` | signed by `32473.2.1` and `32473.2.2` | rejected | rejected |
| `cert_5_4.pem` | `[0, 8)` | not signed | rejected | accepted |
| `cert_5_5.pem` | `[4, 6)` | signed by `32473.1`; one bit of the inclusion proof flipped | rejected | rejected |
| `cert_5_6.pem` | `[4, 6)` | signed by `32473.1`; the proof is not a whole number of bytes | rejected | rejected |
| `cert_5_7.pem` | `[4, 6)` | signed by three cosigners, out of order | rejected | rejected |
| `cert_5_8.pem` | `[4, 6)` | signed by `32473.1`, with signatures of two cosigners that do not exist | accepted | rejected |
| `cert_5_9.pem` | `[0, 8)` | signed by `32473.1` and `32473.2.3` | accepted | accepted |
| `cert_5_10.pem` | `[4, 6)` | signed by `32473.1`; the signature algorithm inside the signed part is Ed25519 | rejected | rejected |
| `cert_7_0.pem` | `[6, 8)` | signed by `32473.1`; the log entry has an extension | accepted | rejected |
| `cert_7_1.pem` | `[0, 8)` | not signed; the log entry has an extension | rejected | accepted |
| `cert_8_0.pem` | `[8, 13)` | signed by `32473.1`; for client authentication only | accepted | accepted |
| `cert_9_0.pem` | `[8, 13)` | signed by `32473.1`; expired on 2021-01-01 | accepted | accepted |
| `cert_12_0.pem` | `[8, 13)` | signed by `32473.1` and `32473.2.2` | accepted | accepted |
| `cert_12_1.pem` | `[8, 13)` | not signed | rejected | accepted |
| `cert_13_0.pem` | `[13, 14)` | signed by `32473.1`; for a certification authority | accepted | rejected |

The tool's verifier checks the proof of a certificate and nothing else, so it accepts
`cert_8_0.pem` and `cert_9_0.pem`. rustls rejects the first for its key usage, before it
looks at the proof, and accepts the second only at a time before it expired. It rejects
`cert_13_0.pem` as the certificate of a server, and does not accept `subordinate.end.pem`
with it: only what the Merkle Tree certification authority issued itself is accepted.

The trusted subtrees of `policy.txt`, with their hashes as the tool printed them:

| Subtree of log 1 | SHA-256, in base64 |
| --- | --- |
| `[0, 8)` | `6u1I042rWNEMEYRAQ76h6wsw99zb2lXgJavZhNZwLnQ=` |
| `[8, 13)` | `DkWm/lGc2hFVYlVWkJc5u/CqEwiq3HEsWP8Gxh2GQWE=` |

## Making them again

The tool is the `demo` directory of <https://github.com/ietf-plants-wg/merkle-tree-certs>,
at commit `456af45fb670c81eca9e33f1d7526316aafa143a`. It needs Go 1.27. `plants-07` in
`config.json` is the tool's name for the newest encoding it knows, which is the one of
draft 09.

```console
$ go build -o demo .
$ ./demo generate -config config.json -out .
$ ./demo verify -ca-cert ca_cert.pem cert_5_0.pem
$ ./demo verify -ca-cert ca_cert.pem -policy policy.txt cert_5_0.pem
```

The signatures are not deterministic, so new certificates differ from these in their
signatures. The hashes of the subtrees stay the same.

`cert_13_0.pem` is from a second run of the tool, after entry 13 was added to
`config.json`. The certificates without signatures came out the same as in the first run,
byte for byte.

`subordinate.end.pem` was made with OpenSSL 3.5. `subordinate.ca.pem` is the `CERTIFICATE`
block of `cert_13_0.pem`, and `ext.cnf` asks for the name `testserver.com`, the key usage
`digitalSignature`, the extended key usage `serverAuth` and `CA:FALSE`:

```console
$ openssl req -new -key test-ca/ecdsa-p256/end.key -subj /CN=testserver.com -out end.csr
$ openssl x509 -req -in end.csr -CA subordinate.ca.pem \
      -CAkey test-ca/ecdsa-p256/inter.key -set_serial 0x0b -sha256 -extfile ext.cnf \
      -not_before 20200101000000Z -not_after 20491231235959Z -out subordinate.end.pem
```

`ca.revoked.crl.pem` was made with OpenSSL 3.5, from the private key of `32473.1` in
`config.json` and an `index.txt` that names the serial number `01000000000005` as revoked:

```console
$ openssl ca -gencrl -config openssl.cnf -keyfile ca.key.pem -cert ca_cert.pem \
      -out ca.revoked.crl.pem
```
