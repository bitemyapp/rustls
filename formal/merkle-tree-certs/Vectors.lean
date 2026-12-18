/-
The test vectors of draft-ietf-plants-merkle-tree-certs-09, Appendix C, computed with the
definitions of `Mtc.Tree` and compared with the published values.

The hash is SHA-256, written here from FIPS 180-4 and checked first against published
digests. `main` prints one line for each check, and fails if any value differs.
-/
import Mtc.Tree

namespace Vectors

namespace Sha256

/-- The rotate right operation `ROTR^n(x)`, for `0 < n < 32` (FIPS 180-4, Section 3.2). -/
def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- `Ch(x, y, z)` (FIPS 180-4, Section 4.1.2). -/
def ch (x y z : UInt32) : UInt32 := (x &&& y) ^^^ ((~~~x) &&& z)

/-- `Maj(x, y, z)` (FIPS 180-4, Section 4.1.2). -/
def maj (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- The upper-case `Σ0(x)` (FIPS 180-4, Section 4.1.2). -/
def bigSigma0 (x : UInt32) : UInt32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22

/-- The upper-case `Σ1(x)` (FIPS 180-4, Section 4.1.2). -/
def bigSigma1 (x : UInt32) : UInt32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25

/-- The lower-case `σ0(x)` (FIPS 180-4, Section 4.1.2). -/
def smallSigma0 (x : UInt32) : UInt32 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)

/-- The lower-case `σ1(x)` (FIPS 180-4, Section 4.1.2). -/
def smallSigma1 (x : UInt32) : UInt32 := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)

/-- The constants `K0` to `K63` (FIPS 180-4, Section 4.2.2). -/
def K : Vector UInt32 64 :=
  #v[
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
  ]

/--
Eight 32-bit words: a hash value `H`, or the working variables `a` to `h` (FIPS 180-4,
Section 6.2.2).
-/
structure Words where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

/-- The initial hash value (FIPS 180-4, Section 5.3.3). -/
def initial : Words :=
  { a := 0x6a09e667, b := 0xbb67ae85, c := 0x3c6ef372, d := 0xa54ff53a,
    e := 0x510e527f, f := 0x9b05688c, g := 0x1f83d9ab, h := 0x5be0cd19 }

/--
The padded message (FIPS 180-4, Section 5.1.1): the message, the byte `0x80`, the fewest
zero bytes that bring the length to 56 modulo 64, and the length of the message in bits as a
64-bit big-endian integer. Its length is a multiple of 64 bytes.
-/
def pad (message : ByteArray) : ByteArray := Id.run do
  let zeros := (64 + 56 - (message.size + 1) % 64) % 64
  let bits := (8 * message.size).toUInt64
  let mut padded := message.push 0x80
  for _ in 0...zeros do
    padded := padded.push 0x00
  for i in 0...8 do
    padded := padded.push (bits >>> (56 - 8 * i).toUInt64).toUInt8
  return padded

/-- The 32-bit word at offset `i` of `bytes`, big-endian (FIPS 180-4, Section 3.1). -/
def word (bytes : ByteArray) (i : Nat) (h : i + 3 < bytes.size) : UInt32 :=
  bytes[i].toUInt32 <<< 24 ||| bytes[i + 1].toUInt32 <<< 16 |||
    bytes[i + 2].toUInt32 <<< 8 ||| bytes[i + 3].toUInt32

/-- Block `i` of a padded message, as sixteen words (FIPS 180-4, Section 5.2.1). -/
def block (padded : ByteArray) (i : Nat) (h : i < padded.size / 64) : Vector UInt32 16 :=
  Vector.ofFn fun j => word padded (64 * i + 4 * j.val) (by omega)

/-- The message schedule `W0` to `W63` of a block (FIPS 180-4, Section 6.2.2, step 1). -/
def schedule (block : Vector UInt32 16) : Vector UInt32 64 := Id.run do
  let mut w := block ++ Vector.replicate 48 (0 : UInt32)
  for ht : t in 16...64 do
    w := w.set t (smallSigma1 w[t - 2] + w[t - 7] + smallSigma0 w[t - 15] + w[t - 16])
  return w

/--
The working variables after one more round, for the constant `k` and the schedule word `w`
of that round (FIPS 180-4, Section 6.2.2, step 3).
-/
def round (v : Words) (k w : UInt32) : Words :=
  let t1 := v.h + bigSigma1 v.e + ch v.e v.f v.g + k + w
  let t2 := bigSigma0 v.a + maj v.a v.b v.c
  { a := t1 + t2, b := v.a, c := v.b, d := v.c, e := v.d + t1, f := v.e, g := v.f, h := v.g }

/-- The hash value after one more block (FIPS 180-4, Section 6.2.2, steps 1 to 4). -/
def compress (hash : Words) (block : Vector UInt32 16) : Words := Id.run do
  let w := schedule block
  let mut v := hash
  for ht : t in 0...64 do
    v := round v K[t] w[t]
  return { a := hash.a + v.a, b := hash.b + v.b, c := hash.c + v.c, d := hash.d + v.d,
           e := hash.e + v.e, f := hash.f + v.f, g := hash.g + v.g, h := hash.h + v.h }

/--
The message digest of a final hash value: its words, big-endian (FIPS 180-4, Section 6.2.2).
-/
def Words.toBytes (v : Words) : ByteArray := Id.run do
  let mut bytes := ByteArray.empty
  for x in [v.a, v.b, v.c, v.d, v.e, v.f, v.g, v.h] do
    bytes := bytes.push (x >>> 24).toUInt8 |>.push (x >>> 16).toUInt8
      |>.push (x >>> 8).toUInt8 |>.push x.toUInt8
  return bytes

end Sha256

/-- SHA-256 of a message of less than `2^61` bytes (FIPS 180-4, Section 6.2). -/
def sha256 (message : ByteArray) : ByteArray := Id.run do
  let padded := Sha256.pad message
  let mut hash := Sha256.initial
  for hi : i in 0...padded.size / 64 do
    hash := Sha256.compress hash (Sha256.block padded i hi.2)
  return hash.toBytes

/-- The bytes in lowercase hexadecimal. -/
def hex (bytes : ByteArray) : String := Id.run do
  let mut text := ""
  for byte in bytes do
    text := text.push (Nat.digitChar (byte.toNat / 16)) |>.push (Nat.digitChar (byte.toNat % 16))
  return text

/-- One line of the report: a value computed here, and the value it is expected to have. -/
structure Check where
  name : String
  computed : String
  expected : String
  /-- More about the computed value, printed when it is not the expected one. -/
  detail : Option String := none

/-- Whether the computed value is the expected one. -/
def Check.ok (check : Check) : Bool := check.computed == check.expected

/-- The line of the report for a check. -/
def Check.line (check : Check) : String :=
  let verdict := if check.ok then "ok" else "MISMATCH"
  s!"{check.name}: {check.computed}; expected {check.expected}: {verdict}"

/--
SHA-256 against published digests: of the empty message, of the three example messages of
FIPS 180-2, Appendix B, which are "abc", a message of 56 bytes and a million "a", and of a
message of 112 bytes.
-/
def sha256Checks : List Check :=
  let message56 := "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
  let message112 := "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmn"
    ++ "hijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
  [ ("the empty message", ByteArray.empty,
      "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
    ("\"abc\"", "abc".toUTF8,
      "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
    ("\"abcdbcde...nopq\" (56 bytes)", message56.toUTF8,
      "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
    ("\"abcdefgh...nopqrstu\" (112 bytes)", message112.toUTF8,
      "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"),
    ("one million \"a\"", ByteArray.mk (Array.replicate 1000000 0x61),
      "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0") ].map
    fun (name, message, digest) =>
      { name := s!"SHA-256 of {name}", computed := hex (sha256 message), expected := digest }

/-- The hash operations of a Merkle Tree (RFC 9162, Section 2.1.1), with SHA-256. -/
def hasher : Mtc.Hasher ByteArray ByteArray where
  empty := sha256 ByteArray.empty
  leaf entry := sha256 (ByteArray.mk #[0x00] ++ entry)
  node left right := sha256 (ByteArray.mk #[0x01] ++ left ++ right)

/-- Entry `d[i]` of the tree of Appendix C.1: the single byte `i`. -/
def entry (i : Nat) : ByteArray := ByteArray.mk #[i.toUInt8]

/-- The tree of Appendix C.1: the entries `d[0]` to `d[129]`. -/
def entries : List ByteArray := (List.range 130).map entry

/--
The valid subtrees `[start, stop)` of a tree of `size` entries, in the order of Appendix
C.1.1, where the size is 130: "For each value of end from 0 to 130, and each value of start
from 0 to end, if [start, end) is a valid subtree". `Mtc.ValidSubtree` decides which are
valid.
-/
def validSubtrees (size : Nat) : Array (Nat × Nat) := Id.run do
  let mut found := #[]
  for stop in 0...=size do
    for start in 0...=stop do
      if Mtc.ValidSubtree start stop then
        found := found.push (start, stop)
  return found

/--
The text of Appendix C.1.1: for each of the subtrees, a line `[START, END) HASH`, where
`HASH` is the `Mtc.subtreeHash` of the subtree in `entries`.
-/
def subtreeHashLines (subtrees : Array (Nat × Nat)) : String := Id.run do
  let mut text := ""
  for (start, stop) in subtrees do
    text := text ++ s!"[{start}, {stop}) {hex (Mtc.subtreeHash hasher entries start stop)}\n"
  return text

/-- Appendix C.1.1: the SHA-256 of the subtree hashes of all the valid subtrees. -/
def subtreeHashesCheck (subtrees : Array (Nat × Nat)) : Check :=
  { name := s!"Appendix C.1.1, SHA-256 of the hashes of {subtrees.size} subtrees",
    computed := hex (sha256 (subtreeHashLines subtrees).toUTF8),
    expected := "b82806ad4265bb151c1119c0f4db437bb4d1a1f887b3a7fba1cd4ebf552e3e81" }

/-- An entry of a valid subtree, with the hash of the subtree and the entry's proof. -/
structure Inclusion where
  start : Nat
  stop : Nat
  index : Nat
  /-- The `Mtc.subtreeHash` of `[start, stop)` in `entries`. -/
  subtreeHash : ByteArray
  /-- The `Mtc.subtreePath` of entry `index` of `[start, stop)` in `entries`. -/
  proof : List ByteArray

/--
The subtree inclusion proofs of Appendix C.1.2: for each of the subtrees, in their order,
"each index from start to end - 1".
-/
def subtreeInclusions (subtrees : Array (Nat × Nat)) : Array Inclusion := Id.run do
  let mut found := #[]
  for (start, stop) in subtrees do
    let subtreeHash := Mtc.subtreeHash hasher entries start stop
    for index in start...stop do
      let proof := Mtc.subtreePath hasher entries start stop index
      found := found.push { start, stop, index, subtreeHash, proof }
  return found

/--
The text of Appendix C.1.2: for each inclusion, a line `INDEX [START, END)` followed by a
space and a hash, for each hash of the proof.
-/
def inclusionProofLines (inclusions : Array Inclusion) : String := Id.run do
  let mut text := ""
  for inclusion in inclusions do
    text := text ++ s!"{inclusion.index} [{inclusion.start}, {inclusion.stop})"
    for hash in inclusion.proof do
      text := text ++ " " ++ hex hash
    text := text ++ "\n"
  return text

/-- Appendix C.1.2: the SHA-256 of the subtree inclusion proofs of all the valid subtrees. -/
def inclusionProofsCheck (inclusions : Array Inclusion) : Check :=
  { name := s!"Appendix C.1.2, SHA-256 of {inclusions.size} subtree inclusion proofs",
    computed := hex (sha256 (inclusionProofLines inclusions).toUTF8),
    expected := "ac2a8f989e44d99e399db448050ff5f19757df53cfb716aa81015d3955d8163f" }

/-- An evaluator of subtree inclusion proofs, with the arguments of `Mtc.evaluate`. -/
structure Evaluator where
  name : String
  evaluate : Nat → Nat → Nat → ByteArray → List ByteArray → Option ByteArray

/--
The evaluators of `Mtc.Tree`: the procedure of Section 4.3.2 as it is written, and as rustls
writes it.
-/
def evaluators : List Evaluator :=
  [ { name := "Mtc.evaluate", evaluate := Mtc.evaluate hasher },
    { name := "Mtc.evaluateByWalk", evaluate := Mtc.evaluateByWalk hasher } ]

/-- A proof to give to an evaluator for each inclusion, and what the evaluator must do. -/
structure Variant where
  name : String
  /-- The proof to evaluate, or `none` for an inclusion that has no such proof. -/
  proof : Inclusion → Option (List ByteArray)
  /-- Whether evaluation must return the subtree hash. Otherwise it must return `none`. -/
  accepted : Bool

/--
The proofs given to the evaluators: the inclusion proof, which must evaluate to the subtree
hash, and the proof with its last hash removed or with one more hash, which must fail.

A proof is a list of hashes here, and a string of bytes in the draft. So a proof is made
shorter or longer by a whole hash, and one that is not a whole number of hashes has no
counterpart.
-/
def variants : List Variant :=
  [ { name := "the proof", proof := fun inclusion => some inclusion.proof, accepted := true },
    { name := "the proof without its last hash",
      proof := fun inclusion =>
        if inclusion.proof.isEmpty then none else some inclusion.proof.dropLast,
      accepted := false },
    { name := "the proof and then the subtree hash",
      proof := fun inclusion => some (inclusion.proof ++ [inclusion.subtreeHash]),
      accepted := false },
    { name := "the proof and then 32 zero bytes",
      proof := fun inclusion => some (inclusion.proof ++ [ByteArray.mk (Array.replicate 32 0)]),
      accepted := false } ]

/-- How many proof evaluations returned `none`, the subtree hash, or another hash. -/
structure Tally where
  none : Nat := 0
  subtreeHash : Nat := 0
  otherHash : Nat := 0

/-- The tally with one more result, for a subtree of the given hash. -/
def Tally.count (tally : Tally) (subtreeHash : ByteArray) : Option ByteArray → Tally
  | .none => { tally with none := tally.none + 1 }
  | .some hash =>
    if hash = subtreeHash then { tally with subtreeHash := tally.subtreeHash + 1 }
    else { tally with otherHash := tally.otherHash + 1 }

/-- The tally, as the report prints it. -/
def Tally.describe (tally : Tally) : String :=
  s!"none for {tally.none}, the subtree hash for {tally.subtreeHash}, "
    ++ s!"another hash for {tally.otherHash}"

/--
What an evaluator returns for a variant of the proofs, over all the inclusions, against what
it must return. The detail is the first inclusion for which it returns something else.
-/
def evaluationCheck (inclusions : Array Inclusion) (variant : Variant)
    (evaluator : Evaluator) : Check := Id.run do
  let mut computed : Tally := {}
  let mut expected : Tally := {}
  let mut detail := none
  for inclusion in inclusions do
    if let some proof := variant.proof inclusion then
      let result := evaluator.evaluate inclusion.start inclusion.stop inclusion.index
        (hasher.leaf (entry inclusion.index)) proof
      let required := if variant.accepted then some inclusion.subtreeHash else none
      computed := computed.count inclusion.subtreeHash result
      expected := expected.count inclusion.subtreeHash required
      if detail.isNone ∧ result ≠ required then
        detail := some <|
          s!"entry {inclusion.index} of [{inclusion.start}, {inclusion.stop}) gives "
            ++ (result.map hex).getD "none"
  return { name := s!"{evaluator.name} of {variant.name}",
           computed := computed.describe, expected := expected.describe, detail }

/-- Every evaluator on every variant of the proofs of Appendix C.1.2. -/
def evaluationChecks (inclusions : Array Inclusion) : List Check :=
  variants.flatMap fun variant => evaluators.map (evaluationCheck inclusions variant)

/-- Appendix C.2.1: ranges `(start, stop)`, and whether each is a valid subtree. -/
def rangeCases : List (Nat × Nat × Bool) :=
  [ (0, 2 ^ 47 + 1, true), (0, 2 ^ 48 - 1, true), (0, 2 ^ 62 + 1, true),
    (0, 2 ^ 63 - 1, true), (0, 2 ^ 63 + 1, true), (0, 2 ^ 64 - 1, true),
    (2 ^ 46, 2 ^ 47 + 1, false), (2 ^ 46, 2 ^ 48 - 1, false), (2 ^ 61, 2 ^ 62 + 1, false),
    (2 ^ 61, 2 ^ 63 - 1, false), (2 ^ 62, 2 ^ 63 + 1, false), (2 ^ 62, 2 ^ 64 - 1, false) ]

/-- Appendix C.2.1: what `Mtc.ValidSubtree` decides for each range. -/
def rangeChecks : List Check :=
  rangeCases.map fun (start, stop, valid) =>
    { name := s!"Appendix C.2.1, [{start}, {stop}) is a valid subtree",
      computed := toString (decide (Mtc.ValidSubtree start stop)),
      expected := toString valid }

end Vectors

open Vectors in
/--
Prints the checks, one on each line, and how many did not give the expected value. The exit
status is zero if all of them did.
-/
def main : IO UInt32 := do
  let subtrees := validSubtrees entries.length
  let inclusions := subtreeInclusions subtrees
  let checks := sha256Checks
    ++ [subtreeHashesCheck subtrees, inclusionProofsCheck inclusions]
    ++ evaluationChecks inclusions ++ rangeChecks
  let mut mismatches := 0
  for check in checks do
    IO.println check.line
    unless check.ok do
      mismatches := mismatches + 1
      if let some detail := check.detail then
        IO.println s!"  first: {detail}"
  IO.println s!"{checks.length} checks, {mismatches} with a mismatch"
  return if mismatches = 0 then 0 else 1
