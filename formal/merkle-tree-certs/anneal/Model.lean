/-
The functions of `rustls/src/webpki/mtc/index.rs` as functions of natural numbers, and the
proofs that they compute what `Mtc.Index` defines.

Nothing here refers to the compiled Rust. `Proof` shows that the compiled functions compute
these ones on arguments that fit `u64`.
-/
module
prelude
public import Mtc.Index
public import Init.Data.Nat.Bitwise.Basic
import Init.Omega
import Init.RCases
import Init.ByCases
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Dvd

@[expose] public section

namespace Model

/-- `x | (x >> k)`, one step of the Rust `low_mask`. -/
def smear (x k : Nat) : Nat := x ||| (x >>> k)

/-- The Rust `low_mask`. -/
def lowMask (x : Nat) : Nat :=
  smear (smear (smear (smear (smear (smear x 1) 2) 4) 8) 16) 32

/-- The Rust `is_valid_subtree`. -/
def isValidSubtree (start stop : Nat) : Bool :=
  if stop ≤ start then decide (start = stop)
  else decide (start &&& lowMask (stop - start - 1) = 0)

/-- The Rust `sibling_on_left`. -/
def siblingOnLeft (index : Nat) : Bool := decide (index &&& 1 = 1)

/-- The Rust `sibling_on_right`. -/
def siblingOnRight (index last : Nat) : Bool :=
  decide (index &&& 1 = 0) && decide (index < last)

/-- The Rust `entry_index`. -/
def entryIndex (serial : Nat) : Nat := serial &&& (2 ^ 48 - 1)

/-- The Rust `log_number`. -/
def logNumber (serial : Nat) : Nat := (serial >>> 48) % 2 ^ 16

/--
If bit `i` of `y` is set exactly when `x` has a set bit among the `n` from `i` up, then bit
`i` of `smear y n` is set exactly when `x` has a set bit among the `n + n` from `i` up.
-/
theorem testBit_smear {x y n : Nat}
    (h : ∀ i, y.testBit i = true ↔ ∃ j, j < n ∧ x.testBit (i + j) = true) (i : Nat) :
    (smear y n).testBit i = true ↔ ∃ j, j < n + n ∧ x.testBit (i + j) = true := by
  simp only [smear, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true, h]
  constructor
  · rintro (⟨j, hj, hb⟩ | ⟨j, hj, hb⟩)
    · exact ⟨j, by omega, hb⟩
    · exact ⟨n + j, by omega, by rw [show i + (n + j) = n + i + j by omega]; exact hb⟩
  · rintro ⟨j, hj, hb⟩
    by_cases hjn : j < n
    · exact .inl ⟨j, hjn, hb⟩
    · exact .inr ⟨j - n, by omega, by rw [show n + i + (j - n) = i + j by omega]; exact hb⟩

/-- Bit `i` of `lowMask x` is set exactly when `x` has a set bit at `i` or above. -/
theorem testBit_lowMask {x : Nat} (hx : x < 2 ^ 64) (i : Nat) :
    (lowMask x).testBit i = true ↔ 2 ^ i ≤ x := by
  have h1 : ∀ i, x.testBit i = true ↔ ∃ j, j < 1 ∧ x.testBit (i + j) = true :=
    fun i => ⟨fun h => ⟨0, by omega, h⟩, fun ⟨j, hj, h⟩ => by
      have : j = 0 := by omega
      subst this; exact h⟩
  have h64 := testBit_smear (testBit_smear (testBit_smear (testBit_smear (testBit_smear
    (testBit_smear h1))))) i
  rw [lowMask, h64]
  constructor
  · rintro ⟨j, -, hb⟩
    exact Nat.le_trans (Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_right i j))
      (Nat.ge_two_pow_of_testBit hb)
  · intro h
    obtain ⟨k, hk, hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
    refine ⟨k - i, ?_, by rw [show i + (k - i) = k by omega]; exact hb⟩
    by_cases hk64 : k < 64
    · omega
    · have := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right Nat.two_pos (by omega : 64 ≤ k)))
      rw [this] at hb
      cases hb

/-- Every number has a bit width: the least `w` with `x < 2 ^ w`. -/
theorem exists_bitWidth (x : Nat) : ∃ w, x < 2 ^ w ∧ ∀ k, x < 2 ^ k → w ≤ k := by
  suffices h : ∀ n, x < 2 ^ n → ∃ w, x < 2 ^ w ∧ ∀ k, x < 2 ^ k → w ≤ k from
    h x Nat.lt_two_pow_self
  intro n
  induction n with
  | zero => exact fun h => ⟨0, h, fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    intro h
    by_cases hn : x < 2 ^ n
    · exact ih hn
    · exact ⟨n + 1, h, fun k hk => (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
        (Nat.lt_of_le_of_lt (Nat.le_of_not_lt hn) hk)⟩

/-- With `w` the bit width of `x`, `lowMask x` has the low `w` bits set, and no others. -/
theorem lowMask_eq {x w : Nat} (hx : x < 2 ^ 64) (hw : x < 2 ^ w)
    (hmin : ∀ k, x < 2 ^ k → w ≤ k) : lowMask x = 2 ^ w - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff, testBit_lowMask hx, decide_eq_true_iff]
  constructor
  · exact fun h => (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (Nat.lt_of_le_of_lt h hw)
  · exact fun h => Nat.le_of_not_lt fun hlt => by have := hmin i hlt; omega

/-- With `w` the bit width of `x`, the bit ceiling of `x + 1` is `2 ^ w`. -/
theorem isBitCeil_succ {x w : Nat} (hw : x < 2 ^ w) (hmin : ∀ k, x < 2 ^ k → w ≤ k) :
    Mtc.IsBitCeil (x + 1) (2 ^ w) :=
  ⟨⟨w, rfl⟩, hw, fun _ ⟨k, hk⟩ hq => hk ▸ Nat.pow_le_pow_right Nat.two_pos (hmin k (hk ▸ hq))⟩

/-- A number has one bit ceiling. -/
theorem isBitCeil_unique {n p q : Nat} (hp : Mtc.IsBitCeil n p) (hq : Mtc.IsBitCeil n q) :
    p = q :=
  Nat.le_antisymm (hp.2.2 q hq.1 hq.2.1) (hq.2.2 p hp.1 hp.2.1)

/-- `isValidSubtree` decides `Mtc.ValidSubtree` for sizes that fit `u64`. -/
theorem isValidSubtree_iff {start stop : Nat} (h : stop - start - 1 < 2 ^ 64) :
    isValidSubtree start stop = true ↔ Mtc.ValidSubtree start stop := by
  unfold isValidSubtree
  split
  · rw [decide_eq_true_iff]
    constructor
    · rintro rfl
      exact ⟨0, rfl, 1, ⟨⟨0, rfl⟩, Nat.zero_le _, fun _ ⟨k, hk⟩ _ => hk ▸ Nat.one_le_two_pow⟩,
        start, (Nat.one_mul _).symm⟩
    · rintro ⟨size, rfl, -⟩
      omega
  · obtain ⟨w, hw, hmin⟩ := exists_bitWidth (stop - start - 1)
    have hceil := isBitCeil_succ hw hmin
    rw [decide_eq_true_iff, lowMask_eq h hw hmin, Nat.and_two_pow_sub_one_eq_mod]
    constructor
    · exact fun hmod => ⟨stop - start - 1 + 1, by omega, 2 ^ w, hceil, start / 2 ^ w,
        (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm⟩
    · rintro ⟨size, hsize, p, hp, c, hc⟩
      have : size = stop - start - 1 + 1 := by omega
      subst this
      rw [hc, isBitCeil_unique hp hceil, Nat.mul_mod_right]

/-- `siblingOnLeft` decides whether `Mtc.sibling` is `left`, whatever the last node. -/
theorem siblingOnLeft_iff (index last : Nat) :
    siblingOnLeft index = true ↔ Mtc.sibling index last = .left := by
  unfold siblingOnLeft Mtc.sibling
  rw [decide_eq_true_iff, Nat.and_one_is_mod]
  repeat' split
  all_goals simp [*]

/-- `siblingOnRight` decides whether `Mtc.sibling` is `right`. -/
theorem siblingOnRight_iff (index last : Nat) :
    siblingOnRight index last = true ↔ Mtc.sibling index last = .right := by
  unfold siblingOnRight Mtc.sibling
  rw [Nat.and_one_is_mod]
  repeat' split
  all_goals simp [*] <;> omega

/-- `logNumber` and `entryIndex` are the two parts of a serial number that fits `u64`. -/
theorem serialNames {serial : Nat} (h : serial < 2 ^ 64) :
    logNumber serial < 2 ^ 16 ∧
      Mtc.SerialNames serial (logNumber serial) (entryIndex serial) := by
  unfold logNumber entryIndex Mtc.SerialNames
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  omega

end Model

end
