# A Lean 4 specification of Merkle Tree Certificate proofs

This directory holds a Lean 4 specification of the Merkle Tree arithmetic of
[draft-ietf-plants-merkle-tree-certs-09], proofs about it, and a machine-checked proof that
part of the Rust in `rustls/src/webpki/mtc` computes what the specification says.

It is not part of the build of rustls, and nothing in rustls depends on it.

## What is specified

`Mtc/Index.lean`, `Mtc/BitCeil.lean` and `Mtc/Tree.lean` restate the draft. They were written
from its text, and do not follow the Rust.

| Definition | Draft | What it is |
| --- | --- | --- |
| `Mtc.ValidSubtree` | Section 4.1 | `start <= end`, and `start` is a multiple of `BIT_CEIL(end - start)` |
| `Mtc.sibling` | Appendix B.1 | on which side a node of a level has its sibling, if it has one |
| `Mtc.SerialNames` | Section 6.2 | the log number and entry index that a serial number names |
| `Mtc.mth`, `Mtc.path` | RFC 9162, Sections 2.1.1 and 2.1.3 | the Merkle Tree Hash and the inclusion proof, over any hash function |
| `Mtc.subtreeHash`, `Mtc.subtreePath` | Section 4.3 | the hash of a subtree, and a subtree inclusion proof |
| `Mtc.evaluate` | Section 4.3.2 | the draft's procedure for evaluating a subtree inclusion proof |
| `Mtc.walk`, `Mtc.evaluateByWalk` | | the evaluation as rustls writes it: one loop, driven by `Mtc.sibling` |

The hash function is a parameter: a function for leaves and a function for inner nodes.
Nothing is assumed of it. Where a theorem needs collision resistance, its conclusion has
"or the hash function has a collision" as an alternative.

## What is proved in Lean

`Mtc/Theorems.lean` has the statements, and `Mtc/Lemmas.lean` what their proofs need. None
uses `sorry`, `native_decide` or an axiom beyond the three that Lean's standard library uses
(`propext`, `Classical.choice`, `Quot.sound`). `Mtc/Audit.lean` prints the axioms of each.

- **The form of the validity test.** A subtree that is not empty is valid exactly if the low
  `BIT_WIDTH(end - start - 1)` bits of `start` are zero (`validSubtree_iff_lowBits`). The
  draft's form needs `BIT_CEIL`, which can be 2<sup>64</sup>; this form fits in 64 bits.
- **The loop is the draft's procedure.** `Mtc.evaluateByWalk` returns what `Mtc.evaluate`
  returns, for every subtree, index, entry hash and proof: the same hash, or failure in the
  same cases (`evaluateByWalk_eq_evaluate`).
- **Completeness.** Every subtree inclusion proof built as Section 4.3 says evaluates to
  the hash of its subtree (`evaluate_subtreePath`).
- **Soundness.** If a proof for entry `index` evaluates, from the hash of an entry `e`, to
  the hash of the subtree `[start, end)` of a log, then `e` is entry `index` of that log, or
  the hash function has a collision (`evaluate_sound_entry`). In the first case the proof is
  also exactly the one that Section 4.3 defines (`evaluate_sound`).

The soundness theorems are reductions, and are to be read as such. "The hash function has a
collision" is a statement that two different inputs with one hash exist. For a function
like SHA-256 they do exist, whether or not anyone can find them, so for SHA-256 the
theorems are true without saying anything. What they show is where a wrong proof that is
accepted would have to come from: the proofs take the two colliding inputs from the hashes
computed while evaluating it. The statements do not record that.

`Vectors.lean` is a program that runs the definitions on the test vectors of Appendix C of
the draft, with a SHA-256 written in Lean: the digest of every subtree hash of
Appendix C.1.1, the digest of every inclusion proof of Appendix C.1.2, and the valid and
invalid subtrees of Appendix C.2.1. It also checks that evaluation fails for each proof
with a hash removed or added.

## What is verified of the Rust

[Anneal] checks a Lean proof against the MIR that the Rust compiler produces for a crate.
`anneal/request.json` gives it `rustls/src/webpki/mtc/index.rs` as a crate by itself. That
file holds the integer arithmetic of the implementation and nothing else:

| Rust function | Verified to compute |
| --- | --- |
| `is_valid_subtree(start, end)` | whether `Mtc.ValidSubtree start end` holds |
| `sibling_on_left(index)` | whether `Mtc.sibling index last` is `left`, for every `last` |
| `sibling_on_right(index, last)` | whether `Mtc.sibling index last` is `right` |
| `log_number(serial)`, `entry_index(serial)` | the two numbers that `Mtc.SerialNames` relates to `serial` |

`anneal/Spec.lean` is the exact statement, for every value of the arguments' types. It
also says that each function returns, and that no call reaches undefined behaviour.
`anneal/Proof.lean` and `anneal/Model.lean` are the proof.

The result, with Anneal 0.2.0-alpha.19 and no `--allow-` option:

```text
[OK] CRATE VERIFIED (7/7 required crate bodies)  [STAGE 0 ALPHA -- EXPERIMENTAL]
  ! CAVEAT   : experimental pointer-free MIR semantics
  ! CAVEAT   : Tier 2 Landlock + seccomp containment shares host mount and PID namespaces
  Subject    : crate `mtc_index` (edition 2024, target x86_64-unknown-linux-gnu)
  Spec Bound : Spec.specs (2 spec module(s))
  Theorem    : Proof.verify : Expected.claim (Trusted.MirSemantics.CrateTheorem)
  Axioms     : [Classical.choice, Quot.sound, propext] (5067 replayed kernel declarations, 0 sorry)
```

The verdict is for the file with the SHA-256
`04a75c8b3951d169a0595458f0f5ea4b776d94c2dbc4e24bddd54a00a8925926`. A change to `index.rs`
needs the verification run again.

The proof was also run against four copies of `index.rs` with one error each: `<=` for `<`
in `sibling_on_right`, `true` for `start == end`, a missing shift in `low_mask`, and 47
index bits. It fails for each of them.

## What is not proved

The two halves meet at `Mtc.sibling` and `Mtc.ValidSubtree`, and no further.

- **The loop that folds hashes.** `Subtree::evaluate_inclusion_proof()` in `tree.rs` is
  written to be `Mtc.walk`: the same two tests, in the same order, on the same two numbers.
  That it is the same is established by reading the two side by side, by running both on
  the vectors of Appendix C, and by a test that compares the Rust with a transcription of
  Section 4.3.2 on subtrees of up to 2<sup>64</sup>-1 entries. It is not machine-checked,
  because the loop works on slices and calls a hash function through a trait object, which
  the alpha of Anneal does not model.
- **Everything else.** Decoding certificates and proofs, building the log entry, the
  signed message, cosigner policies, trusted subtrees and revocation are tested, and not
  proved. The tests include certificates issued by the working group's own tool; see
  `rustls-test/tests/data/mtc/README.md`.
- **SHA-256 and the signature schemes** come from the crypto provider.
- **Anneal is an alpha.** Its verdict rests on its model of MIR, which it calls
  experimental, and on the compiler it captures MIR from. It reports both as caveats.

## Checking it again

The specification, the theorems and the vectors need Lean 4.35.0 (`lean-toolchain`), and
no other package:

```console
$ lake build            # the specification, the proofs and the vectors program
$ lake build Mtc.Audit  # prints the axioms each theorem depends on
$ lake exe vectors      # 27 checks, 0 with a mismatch
```

The verification of the Rust needs [Anneal], which runs on Linux:

```console
$ cargo install --locked cargo-anneal@0.2.0-alpha.19
$ cd anneal
$ cargo anneal verify --request request.json --artifacts /tmp/mtc-anneal \
      --receipt-out /tmp/mtc-anneal.receipt.json
```

[draft-ietf-plants-merkle-tree-certs-09]: https://datatracker.ietf.org/doc/draft-ietf-plants-merkle-tree-certs/09/
[Anneal]: https://github.com/google/anneal
