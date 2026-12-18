/-
What the Rust functions of `rustls/src/webpki/mtc/index.rs` are verified to compute.

Each clause of `property` names a function by the identity Anneal captures it under, and says
what the function returns, for every argument of its type, in terms of the definitions of
`Mtc.Index`. Those definitions restate draft-ietf-plants-merkle-tree-certs-09 and do not
follow the Rust.
-/
module
prelude
public import Trusted.MirSemantics
public import Mtc.Index

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- The Rust `u64` of value `n`. -/
def u64 (n : Nat) : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 n⟩

/-- The Rust `u16` of value `n`. -/
def u16 (n : Nat) : Val := .scalar ⟨.i16, false, BitVec.ofNat 128 n⟩

/--
The function captured under `identity`, called with `args`, returns `ret`.

In full: such a function is in the program; no execution of it on `args` reaches undefined
behaviour or a construct outside the model; none runs forever; and one returns `ret`, as
does every one that ends.
-/
noncomputable def Returns (program : Program) (identity : String) (args : List Val)
    (ret : Val) : Prop :=
  ∃ defId body,
    getElem? program.bodies defId = some body ∧
    body.identity = identity ∧
    SatisfiesPost (entryProgForBody program defId) { args := args }
      (fun out => out = .returned ⟨ret, ⟨[]⟩⟩) ∧
    (¬ Diverges (entryProgForBody program defId) { args := args }) ∧
    Behavior (entryProgForBody program defId) { args := args } (.returned ⟨ret, ⟨[]⟩⟩)

/-- `is_valid_subtree(start, end)` is whether `[start, end)` is a valid subtree. -/
noncomputable def isValidSubtree (program : Program) : Prop :=
  ∀ start stop : Nat, start < 2 ^ 64 → stop < 2 ^ 64 →
    ∃ valid : Bool,
      Returns program "rust-path-v1::is_valid_subtree" [u64 start, u64 stop] (.bool valid) ∧
      (valid = true ↔ Mtc.ValidSubtree start stop)

/--
`sibling_on_left(index)` is whether `Mtc.sibling` puts the sibling of node `index` on the
left, which does not depend on the last node of the level.
-/
noncomputable def siblingOnLeft (program : Program) : Prop :=
  ∀ index : Nat, index < 2 ^ 64 →
    ∃ onLeft : Bool,
      Returns program "rust-path-v1::sibling_on_left" [u64 index] (.bool onLeft) ∧
      ∀ last : Nat, onLeft = true ↔ Mtc.sibling index last = .left

/--
`sibling_on_right(index, last)` is whether `Mtc.sibling` puts the sibling of node `index` on
the right, in a level whose last node is `last`.
-/
noncomputable def siblingOnRight (program : Program) : Prop :=
  ∀ index last : Nat, index < 2 ^ 64 → last < 2 ^ 64 →
    ∃ onRight : Bool,
      Returns program "rust-path-v1::sibling_on_right" [u64 index, u64 last] (.bool onRight) ∧
      (onRight = true ↔ Mtc.sibling index last = .right)

/--
`log_number(serial)` and `entry_index(serial)` are the log number and the entry index that
the serial number names.
-/
noncomputable def serialNumber (program : Program) : Prop :=
  ∀ serial : Nat, serial < 2 ^ 64 →
    ∃ logNumber index : Nat,
      logNumber < 2 ^ 16 ∧
      Returns program "rust-path-v1::log_number" [u64 serial] (u16 logNumber) ∧
      Returns program "rust-path-v1::entry_index" [u64 serial] (u64 index) ∧
      Mtc.SerialNames serial logNumber index

noncomputable def property (program : Program) : Prop :=
  isValidSubtree program ∧ siblingOnLeft program ∧ siblingOnRight program ∧
    serialNumber program

/--
No function of the file is `unsafe`, so none has a safety precondition. The verification
shows of every function, the private `low_mask` included, that no call with arguments of its
types reaches undefined behaviour.
-/
noncomputable def specs : Specs := ⟨fun _ _ => True, property⟩

end Spec

end
