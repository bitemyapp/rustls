/-
Index arithmetic of Merkle Tree Certificates, as the specification states it.

Section numbers refer to draft-ietf-plants-merkle-tree-certs-09.

This module holds definitions only, and no proofs. It is written over `prelude` and named
`Init` modules because it is also a specification input of the Anneal run in `anneal/`,
which admits nothing broader.
-/
module

prelude
public import Init.Prelude
public import Init.Core
public import Init.NotationExtra
public import Init.Data.Nat.Basic

@[expose] public section

namespace Mtc

/--
`p` is `BIT_CEIL(n)`: "the smallest power of 2 that is greater or equal to `n`" (Section 2).
-/
def IsBitCeil (n p : Nat) : Prop :=
  (∃ k, p = 2 ^ k) ∧ n ≤ p ∧ ∀ q, (∃ k, q = 2 ^ k) → n ≤ q → p ≤ q

/--
`[start, stop)` is a valid subtree (Section 4.1): `start ≤ stop`, and `start` is a multiple of
`BIT_CEIL(stop - start)`.

The size of the subtree is named, so that no subtraction of natural numbers appears.
-/
def ValidSubtree (start stop : Nat) : Prop :=
  ∃ size, stop = start + size ∧ ∃ p, IsBitCeil size p ∧ ∃ c, start = p * c

/--
Where the sibling of a node lies, looking at one level of a Merkle Tree (Appendix B.1).

The constructors are in the order of the variants of the Rust `Sibling`.
-/
inductive Sibling where
  /-- The node is a right child: its sibling is on its left. -/
  | left
  /-- The node is the last of its level and has no sibling: its parent takes its hash. -/
  | none
  /-- The node is a left child and its sibling exists, on its right. -/
  | right

/--
The sibling of node `index` in a level whose last node is `last`, both counted from the left
edge of the tree.
-/
def sibling (index last : Nat) : Sibling :=
  if index % 2 = 1 then .left else if index < last then .right else .none

/--
A certificate serial number names entry `index` of issuance log `logNumber` (Section 6.2):
the serial number is `(logNumber << 48) | index`, and the index has at most 48 bits.
-/
def SerialNames (serial logNumber index : Nat) : Prop :=
  index < 2 ^ 48 ∧ serial = logNumber * 2 ^ 48 + index

end Mtc

end
