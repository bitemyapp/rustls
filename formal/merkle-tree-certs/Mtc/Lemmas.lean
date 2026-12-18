/-
Small facts about the definitions of `Mtc.BitCeil` and `Mtc.Tree`, for `Mtc.Theorems`: what
`BIT_WIDTH` and the split point bound, the entries of a slice, and single steps of `walk` and
of `shiftToOdd`.
-/
import Mtc.Tree

namespace Mtc

variable {ε η : Type}

/-! ## `BIT_WIDTH` and the split point -/

/-- `n` can be represented in `k` bits exactly if `k` is at least `BIT_WIDTH(n)`. -/
theorem bitWidth_le_iff {n k : Nat} : bitWidth n ≤ k ↔ n < 2 ^ k := by
  unfold bitWidth
  by_cases hn : n = 0
  · rw [ite_eq_left hn, hn]
    exact ⟨fun _ => Nat.two_pow_pos k, fun _ => Nat.zero_le k⟩
  · rw [ite_eq_right hn]
    exact Nat.log2_lt hn

/-- The split point `k` of `n > 1` is a power of two, with `k < n ≤ 2k`. -/
theorem splitPoint_eq_two_pow {n : Nat} (hn : 2 ≤ n) :
    ∃ j, splitPoint n = 2 ^ j ∧ 2 ^ j < n ∧ n ≤ 2 ^ (j + 1) := by
  obtain ⟨k, hk⟩ := bitCeil_pow n
  have hle := le_bitCeil n
  have hlt := bitCeil_lt_two_mul (n := n) (by omega)
  cases k with
  | zero =>
    rw [hk, Nat.pow_zero] at hle
    omega
  | succ j =>
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := Nat.pow_succ'
    refine ⟨j, ?_, ?_, ?_⟩
    · unfold splitPoint
      omega
    · omega
    · omega

/-! ## Lists and slices -/

/-- A list of at least two entries begins with two entries. -/
theorem exists_cons_cons_of_two_le_length {D : List ε} (hD : 2 ≤ D.length) :
    ∃ d₀ d₁ rest, D = d₀ :: d₁ :: rest := by
  cases D with
  | nil => exact absurd hD (Nat.not_succ_le_zero 1)
  | cons d₀ D =>
    cases D with
    | nil => exact absurd hD (Nat.not_succ_le_self 1)
    | cons d₁ rest => exact ⟨d₀, d₁, rest, rfl⟩

/-- A slice that ends inside the list has `stop - start` entries. -/
theorem length_slice {D : List ε} {stop : Nat} (start : Nat) (hstop : stop ≤ D.length) :
    (slice D start stop).length = stop - start := by
  unfold slice
  rw [List.length_take, List.length_drop]
  omega

/-- Entry `i` of the slice `D[start:stop]` is entry `start + i` of `D`. -/
theorem getElem?_slice (D : List ε) {start stop i : Nat} (hi : i < stop - start) :
    (slice D start stop)[i]? = D[start + i]? := by
  unfold slice
  rw [List.getElem?_take_of_lt hi, List.getElem?_drop]

/-! ## Siblings -/

/-- An odd node is a right child. -/
theorem sibling_of_odd {index : Nat} (hodd : index % 2 = 1) (last : Nat) :
    sibling index last = .left := by
  rw [sibling, ite_eq_left hodd]

/-- An even node before the last of its level is a left child whose sibling exists. -/
theorem sibling_of_even_of_lt {index last : Nat} (heven : index % 2 = 0) (hlt : index < last) :
    sibling index last = .right := by
  have hodd : ¬index % 2 = 1 := by omega
  rw [sibling, ite_eq_right hodd, ite_eq_left hlt]

/-- An even node that is not before the last of its level has no sibling. -/
theorem sibling_of_even_of_le {index last : Nat} (heven : index % 2 = 0) (hle : last ≤ index) :
    sibling index last = .none := by
  have hodd : ¬index % 2 = 1 := by omega
  have hlt : ¬index < last := by omega
  rw [sibling, ite_eq_right hodd, ite_eq_right hlt]

/-! ## Steps of the walk -/

/-- At the root, a walk with no hashes left ends with the hash it holds. -/
theorem walk_zero_nil (h : Hasher ε η) (node : Nat) (r : η) : walk h node 0 r [] = some r := by
  rw [walk, ite_eq_left rfl]

/-- At the root, a walk with hashes left fails. -/
theorem walk_zero_of_ne_nil (h : Hasher ε η) (node : Nat) (r : η) {proof : List η}
    (hproof : proof ≠ []) : walk h node 0 r proof = none := by
  cases proof with
  | nil => exact absurd rfl hproof
  | cons p rest => rw [walk, ite_eq_left rfl]

/-- Below the root, a right child takes the next hash as its left sibling. -/
theorem walk_left (h : Hasher ε η) {node last : Nat} (hlast : last ≠ 0) (hodd : node % 2 = 1)
    (r p : η) (rest : List η) :
    walk h node last r (p :: rest) = walk h (node / 2) (last / 2) (h.node p r) rest := by
  rw [walk, ite_eq_right hlast, sibling_of_odd hodd]

/-- Below the root, a right child with no hash to take fails. -/
theorem walk_left_nil (h : Hasher ε η) {node last : Nat} (hlast : last ≠ 0)
    (hodd : node % 2 = 1) (r : η) : walk h node last r [] = none := by
  rw [walk, ite_eq_right hlast, sibling_of_odd hodd]

/-- A left child before the last node takes the next hash as its right sibling. -/
theorem walk_right (h : Hasher ε η) {node last : Nat} (heven : node % 2 = 0)
    (hlt : node < last) (r p : η) (rest : List η) :
    walk h node last r (p :: rest) = walk h (node / 2) (last / 2) (h.node r p) rest := by
  have hlast : last ≠ 0 := by omega
  rw [walk, ite_eq_right hlast, sibling_of_even_of_lt heven hlt]

/-- A left child before the last node, with no hash to take, fails. -/
theorem walk_right_nil (h : Hasher ε η) {node last : Nat} (heven : node % 2 = 0)
    (hlt : node < last) (r : η) : walk h node last r [] = none := by
  have hlast : last ≠ 0 := by omega
  rw [walk, ite_eq_right hlast, sibling_of_even_of_lt heven hlt]

/-- An even node that is not before the last goes up a level, and takes nothing from the proof. -/
theorem walk_none (h : Hasher ε η) {node last : Nat} (heven : node % 2 = 0)
    (hle : last ≤ node) (r : η) (proof : List η) :
    walk h node last r proof = walk h (node / 2) (last / 2) r proof := by
  by_cases hlast : last = 0
  · subst hlast
    rw [walk.eq_def, ite_eq_left rfl, walk.eq_def h (node / 2), ite_eq_left (Nat.zero_div 2)]
  · rw [walk.eq_def, ite_eq_right hlast, sibling_of_even_of_le heven hle]

/-! ## Shifting until the low bit is set -/

/-- With its low bit set, `fn` is not shifted. -/
theorem shiftToOdd_of_odd (fuel : Nat) {fn : Nat} (hodd : fn % 2 = 1) (sn : Nat) :
    shiftToOdd fuel fn sn = (fn, sn) := by
  cases fuel with
  | zero => rfl
  | succ fuel => rw [shiftToOdd, ite_eq_left hodd]

/-- Shifting `fn` and `sn` equally keeps `fn` at most `sn`. -/
theorem shiftToOdd_fst_le_snd (fuel : Nat) {fn sn : Nat} (hle : fn ≤ sn) :
    (shiftToOdd fuel fn sn).1 ≤ (shiftToOdd fuel fn sn).2 := by
  induction fuel generalizing fn sn with
  | zero => exact hle
  | succ fuel ih =>
    rw [shiftToOdd]
    split
    · exact hle
    · exact ih (by omega)

/-- Shifting does not make `sn` larger. -/
theorem shiftToOdd_snd_le (fuel fn sn : Nat) : (shiftToOdd fuel fn sn).2 ≤ sn := by
  induction fuel generalizing fn sn with
  | zero => exact Nat.le_refl sn
  | succ fuel ih =>
    rw [shiftToOdd]
    split
    · exact Nat.le_refl sn
    · exact Nat.le_trans (ih (fn / 2) (sn / 2)) (Nat.div_le_self sn 2)

/-- A last node `n ≠ 0` takes the next hash on its left, at the level where `shiftToOdd` stops. -/
theorem walk_self_cons (h : Hasher ε η) {fuel n : Nat} (hn : n ≠ 0) (hfuel : n ≤ fuel)
    (r p : η) (rest : List η) :
    walk h n n r (p :: rest) =
      walk h ((shiftToOdd fuel n n).1 / 2) ((shiftToOdd fuel n n).2 / 2) (h.node p r) rest := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    by_cases hodd : n % 2 = 1
    · rw [shiftToOdd_of_odd (fuel + 1) hodd n]
      exact walk_left h hn hodd r p rest
    · have heven : n % 2 = 0 := by omega
      rw [walk_none h heven (Nat.le_refl n), shiftToOdd, ite_eq_right hodd]
      exact ih (by omega) (by omega)

end Mtc
