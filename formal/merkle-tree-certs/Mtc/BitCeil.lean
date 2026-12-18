/-
`BIT_CEIL` and `BIT_WIDTH`, computed, with the facts about them that the definitions of
`Mtc.Tree` need in order to be accepted: the recursion of the Merkle Tree Hash terminates
because its split point lies strictly inside the list, and whether a subtree is valid can be
decided.
-/
import Mtc.Index

namespace Mtc

/--
A power of two at least `n`, found by doubling `p` at most `fuel` times.

`bitCeil` runs this from `1`, where it finds the smallest one.
-/
def bitCeilFrom : (fuel : Nat) → (p n : Nat) → Nat
  | 0, p, _ => p
  | fuel + 1, p, n => if n ≤ p then p else bitCeilFrom fuel (2 * p) n

/-- `BIT_CEIL(n)` (Section 2). `isBitCeil_bitCeil` shows that it is. -/
def bitCeil (n : Nat) : Nat := bitCeilFrom n 1 n

/--
`BIT_WIDTH(n)` (Section 2): "the smallest integer `b` such that `n` can be represented in `b`
bits", so `BIT_WIDTH(0) = 0`.
-/
def bitWidth (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

/--
"The largest power of two smaller than `n`", for `n > 1` (RFC 9162, Section 2.1.1, where it is
called `k`): `k < n ≤ 2k`.
-/
def splitPoint (n : Nat) : Nat := bitCeil n / 2

theorem bitCeilFrom_bounds : ∀ (fuel p n : Nat), n ≤ p * 2 ^ fuel → p < 2 * n →
    n ≤ bitCeilFrom fuel p n ∧ bitCeilFrom fuel p n < 2 * n
  | 0, p, n, hfuel, hp => by
    simp only [bitCeilFrom]
    simp only [Nat.pow_zero, Nat.mul_one] at hfuel
    exact ⟨hfuel, hp⟩
  | fuel + 1, p, n, hfuel, hp => by
    simp only [bitCeilFrom]
    split
    · exact ⟨by assumption, hp⟩
    · apply bitCeilFrom_bounds fuel (2 * p) n
      · have : p * 2 ^ (fuel + 1) = 2 * p * 2 ^ fuel := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ fuel) 2, ← Nat.mul_assoc, Nat.mul_comm p 2]
        omega
      · omega

theorem bitCeilFrom_pow : ∀ (fuel p n : Nat), (∃ k, p = 2 ^ k) → ∃ k, bitCeilFrom fuel p n = 2 ^ k
  | 0, _, _, hp => by simpa only [bitCeilFrom] using hp
  | fuel + 1, p, n, hp => by
    simp only [bitCeilFrom]
    split
    · exact hp
    · apply bitCeilFrom_pow fuel (2 * p) n
      obtain ⟨k, rfl⟩ := hp
      exact ⟨k + 1, by rw [Nat.pow_succ, Nat.mul_comm]⟩

theorem bitCeil_zero : bitCeil 0 = 1 := rfl

theorem le_bitCeil (n : Nat) : n ≤ bitCeil n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    refine (bitCeilFrom_bounds (n + 1) 1 (n + 1) ?_ (by omega)).1
    have := @Nat.lt_two_pow_self (n + 1)
    omega

theorem bitCeil_lt_two_mul {n : Nat} (hn : 0 < n) : bitCeil n < 2 * n := by
  refine (bitCeilFrom_bounds n 1 n ?_ (by omega)).2
  have := @Nat.lt_two_pow_self n
  omega

theorem bitCeil_pow (n : Nat) : ∃ k, bitCeil n = 2 ^ k :=
  bitCeilFrom_pow n 1 n ⟨0, rfl⟩

theorem bitCeil_pos (n : Nat) : 0 < bitCeil n := by
  obtain ⟨k, hk⟩ := bitCeil_pow n
  rw [hk]
  exact Nat.two_pow_pos k

/-- `bitCeil` computes `BIT_CEIL`. -/
theorem isBitCeil_bitCeil (n : Nat) : IsBitCeil n (bitCeil n) := by
  refine ⟨bitCeil_pow n, le_bitCeil n, ?_⟩
  rintro q ⟨k, rfl⟩ hq
  cases n with
  | zero =>
    rw [bitCeil_zero]
    exact Nat.two_pow_pos k
  | succ n =>
    obtain ⟨j, hj⟩ := bitCeil_pow (n + 1)
    have hlt := bitCeil_lt_two_mul (Nat.succ_pos n)
    rw [hj] at hlt ⊢
    have hjk : 2 ^ j < 2 ^ (k + 1) := by
      rw [Nat.pow_succ]
      omega
    have : j < k + 1 := (Nat.pow_lt_pow_iff_right (by omega)).mp hjk
    exact Nat.pow_le_pow_right (by omega) (by omega)

/-- `BIT_CEIL(n)` is one number. -/
theorem IsBitCeil.eq_bitCeil {n p : Nat} (h : IsBitCeil n p) : p = bitCeil n := by
  have hb := isBitCeil_bitCeil n
  exact Nat.le_antisymm (h.2.2 _ hb.1 hb.2.1) (hb.2.2 _ h.1 h.2.1)

theorem splitPoint_pos {n : Nat} (hn : 2 ≤ n) : 0 < splitPoint n := by
  have := le_bitCeil n
  unfold splitPoint
  omega

theorem splitPoint_lt {n : Nat} (hn : 2 ≤ n) : splitPoint n < n := by
  have := bitCeil_lt_two_mul (n := n) (by omega)
  unfold splitPoint
  omega

/-- Section 4.1, with `BIT_CEIL` computed and the size written as a subtraction. -/
theorem validSubtree_iff (start stop : Nat) :
    ValidSubtree start stop ↔ start ≤ stop ∧ start % bitCeil (stop - start) = 0 := by
  constructor
  · rintro ⟨size, rfl, p, hp, c, hc⟩
    refine ⟨Nat.le_add_right _ _, ?_⟩
    rw [Nat.add_sub_cancel_left, ← hp.eq_bitCeil, hc]
    exact Nat.mul_mod_right p c
  · rintro ⟨hle, hmod⟩
    refine ⟨stop - start, by omega, bitCeil (stop - start), isBitCeil_bitCeil _, ?_⟩
    exact ⟨start / bitCeil (stop - start),
      Nat.eq_mul_of_div_eq_right (Nat.dvd_of_mod_eq_zero hmod) rfl⟩

instance (start stop : Nat) : Decidable (ValidSubtree start stop) :=
  decidable_of_iff _ (validSubtree_iff start stop).symm

end Mtc
