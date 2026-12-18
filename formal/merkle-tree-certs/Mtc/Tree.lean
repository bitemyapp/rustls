/-
Merkle Trees, subtrees and subtree inclusion proofs, as the specifications state them.

Section numbers refer to draft-ietf-plants-merkle-tree-certs-09, and to RFC 9162 where said.
This module holds definitions; `Mtc.Theorems` states and proves what holds of them.
-/
import Mtc.BitCeil

namespace Mtc

/--
The hash operations of a Merkle Tree (RFC 9162, Section 2.1.1), left abstract.

For the tree of an issuance log these are `HASH()`, `HASH(0x00 || d)` and
`HASH(0x01 || left || right)`. Nothing is assumed of them here. The theorems that need
collision resistance state it as a hypothesis, or hand back the collision.
-/
structure Hasher (ε : Type) (η : Type) where
  /-- The hash of the empty tree. -/
  empty : η
  /-- The hash of a tree of one entry. -/
  leaf : ε → η
  /-- The hash of a tree, from the hashes of its left and right children. -/
  node : η → η → η

variable {ε η : Type}

/--
The Merkle Tree Hash `MTH(D)` of a list of entries (RFC 9162, Section 2.1.1).
-/
def mth (h : Hasher ε η) (D : List ε) : η :=
  match D with
  | [] => h.empty
  | [d] => h.leaf d
  | d₀ :: d₁ :: rest =>
    h.node
      (mth h ((d₀ :: d₁ :: rest).take (splitPoint (rest.length + 2))))
      (mth h ((d₀ :: d₁ :: rest).drop (splitPoint (rest.length + 2))))
termination_by D.length
decreasing_by
  · have := splitPoint_lt (n := rest.length + 2) (by omega)
    simp only [List.length_take, List.length_cons]
    omega
  · have := splitPoint_pos (n := rest.length + 2) (by omega)
    simp only [List.length_drop, List.length_cons]
    omega

/--
The Merkle inclusion proof `PATH(m, D)` for entry `m` of `D` (RFC 9162, Section 2.1.3.1).
-/
def path (h : Hasher ε η) (m : Nat) (D : List ε) : List η :=
  match D with
  | [] => []
  | [_] => []
  | d₀ :: d₁ :: rest =>
    if m < splitPoint (rest.length + 2) then
      path h m ((d₀ :: d₁ :: rest).take (splitPoint (rest.length + 2)))
        ++ [mth h ((d₀ :: d₁ :: rest).drop (splitPoint (rest.length + 2)))]
    else
      path h (m - splitPoint (rest.length + 2))
          ((d₀ :: d₁ :: rest).drop (splitPoint (rest.length + 2)))
        ++ [mth h ((d₀ :: d₁ :: rest).take (splitPoint (rest.length + 2)))]
termination_by D.length
decreasing_by
  · have := splitPoint_lt (n := rest.length + 2) (by omega)
    simp only [List.length_take, List.length_cons]
    omega
  · have := splitPoint_pos (n := rest.length + 2) (by omega)
    simp only [List.length_drop, List.length_cons]
    omega

/-- `D[start:stop]`: the entries of `D` from `start` up to, not including, `stop`. -/
def slice (D : List ε) (start stop : Nat) : List ε :=
  (D.drop start).take (stop - start)

/--
The hash of the subtree `[start, stop)` of the Merkle Tree over `D` (Section 4.1):
`MTH(D[start:stop])`.
-/
def subtreeHash (h : Hasher ε η) (D : List ε) (start stop : Nat) : η :=
  mth h (slice D start stop)

/--
The subtree inclusion proof for entry `index` of the subtree `[start, stop)` (Section 4.3):
"a Merkle inclusion proof [...] where m is index - start and the tree inputs are
D[start:end]".
-/
def subtreePath (h : Hasher ε η) (D : List ε) (start stop index : Nat) : List η :=
  path h (index - start) (slice D start stop)

/--
Section 4.3.2, step 4.2.2: "Until LSB(fn) is set, right-shift fn and sn equally."

`fuel` bounds the number of shifts. `evalLoop` passes `fn`, which is more than the number of
low zero bits of a `fn` that is not zero; for `fn = 0` the specification's loop would not
end, and this one stops.
-/
def shiftToOdd : (fuel : Nat) → (fn sn : Nat) → Nat × Nat
  | 0, fn, sn => (fn, sn)
  | fuel + 1, fn, sn => if fn % 2 = 1 then (fn, sn) else shiftToOdd fuel (fn / 2) (sn / 2)

/--
Section 4.3.2, steps 4 to 6: the loop over the hashes of an inclusion proof.

`r` is the hash built so far, and `fn` and `sn` are the specification's variables of those
names. The result is `none` where the specification says to fail proof evaluation.
-/
def evalLoop (h : Hasher ε η) (fn sn : Nat) (r : η) : List η → Option η
  -- Step 5: "If sn is not zero, fail proof evaluation." Step 6: "Return r".
  | [] => if sn = 0 then some r else none
  | p :: rest =>
    -- Step 4.1: "If sn is 0, then stop the iteration and fail proof evaluation."
    if sn = 0 then none
    -- Step 4.2: "If LSB(fn) is set, or if fn is equal to sn, then:"
    else if fn % 2 = 1 ∨ fn = sn then
      -- Step 4.2.1 sets r to HASH(0x01 || p || r), step 4.2.2 shifts until LSB(fn) is set,
      -- and step 4.3 shifts once more.
      evalLoop h ((shiftToOdd fn fn sn).1 / 2) ((shiftToOdd fn fn sn).2 / 2) (h.node p r) rest
    else
      -- "Otherwise": step 4.2 sets r to HASH(0x01 || r || p), and step 4.3 shifts once.
      evalLoop h (fn / 2) (sn / 2) (h.node r p) rest

/--
Section 4.3.2: evaluating a subtree inclusion proof `proof` for entry `index`, with hash
`entryHash`, of the subtree `[start, stop)`. The result is the expected subtree hash.
-/
def evaluate (h : Hasher ε η) (start stop index : Nat) (entryHash : η) (proof : List η) :
    Option η :=
  -- Step 1.
  if ValidSubtree start stop ∧ start ≤ index ∧ index < stop then
    -- Steps 2 and 3.
    evalLoop h (index - start) (stop - start - 1) entryHash proof
  else
    none

/--
The evaluation of an inclusion proof as rustls writes it: one step for each level of the
tree, from the entry up, taking a hash from the proof at each level where `Mtc.sibling` says
that the node has a sibling.

`node` and `last` are the positions, in the current level, of the node whose hash is
`current` and of the last node. `Mtc.walk_eq_evalLoop` shows that this computes what the
specification's procedure does.
-/
def walk (h : Hasher ε η) (node last : Nat) (current : η) (proof : List η) : Option η :=
  if last = 0 then
    match proof with
    | [] => some current
    | _ :: _ => none
  else
    match sibling node last, proof with
    | .left, p :: rest => walk h (node / 2) (last / 2) (h.node p current) rest
    | .right, p :: rest => walk h (node / 2) (last / 2) (h.node current p) rest
    | .none, proof => walk h (node / 2) (last / 2) current proof
    | .left, [] => none
    | .right, [] => none
termination_by last
decreasing_by
  all_goals omega

/--
Evaluating a subtree inclusion proof as rustls writes it: `evaluate`, with `walk` in the
place of the specification's loop.
-/
def evaluateByWalk (h : Hasher ε η) (start stop index : Nat) (entryHash : η)
    (proof : List η) : Option η :=
  if ValidSubtree start stop ∧ start ≤ index ∧ index < stop then
    walk h (index - start) (stop - start - 1) entryHash proof
  else
    none

end Mtc
