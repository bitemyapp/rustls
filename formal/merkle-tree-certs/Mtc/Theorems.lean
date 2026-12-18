/-
What holds of the definitions in `Mtc.Tree`.

Three things are shown. The evaluation of inclusion proofs that rustls implements computes
what the procedure of draft-ietf-plants-merkle-tree-certs-09, Section 4.3.2, computes. That
procedure accepts every inclusion proof built as RFC 9162 says to build one. And it accepts
nothing else, short of a collision in the hash function: an inclusion proof that evaluates
to the hash of a subtree proves that the entry is in the subtree, at the index claimed.
-/
import Mtc.Tree
import Mtc.Lemmas

namespace Mtc

variable {ε η : Type}

/-! ## Valid subtrees -/

/-- Section 4.1: "For all x, [0, x) is a valid subtree (0 is a multiple of everything)". -/
theorem validSubtree_zero (stop : Nat) : ValidSubtree 0 stop := by
  rw [validSubtree_iff]
  exact ⟨Nat.zero_le stop, Nat.zero_mod _⟩

/-- Section 4.1: "[x, x) is a valid subtree (BIT_CEIL(0) is 1)". -/
theorem validSubtree_self (x : Nat) : ValidSubtree x x := by
  rw [validSubtree_iff, Nat.sub_self, bitCeil_zero]
  exact ⟨Nat.le_refl x, Nat.mod_one x⟩

/-- `BIT_CEIL(n)` is `2 ^ BIT_WIDTH(n - 1)`, for `n` that is not zero. -/
theorem bitCeil_eq_two_pow_bitWidth {n : Nat} (hn : 0 < n) :
    bitCeil n = 2 ^ bitWidth (n - 1) := by
  have hlt : n - 1 < 2 ^ bitWidth (n - 1) := bitWidth_le_iff.mp (Nat.le_refl _)
  refine (IsBitCeil.eq_bitCeil ⟨⟨_, rfl⟩, by omega, ?_⟩).symm
  rintro q ⟨k, rfl⟩ hq
  exact Nat.pow_le_pow_right (by decide) (bitWidth_le_iff.mpr (by omega))

/--
A subtree that is not empty is valid exactly if the low `BIT_WIDTH(stop - start - 1)` bits of
`start` are zero. This is the form in which rustls checks validity.
-/
theorem validSubtree_iff_lowBits {start stop : Nat} (hlt : start < stop) :
    ValidSubtree start stop ↔ start % 2 ^ bitWidth (stop - start - 1) = 0 := by
  have hsize : 0 < stop - start := by omega
  rw [validSubtree_iff, bitCeil_eq_two_pow_bitWidth hsize]
  exact ⟨fun hvalid => hvalid.2, fun hmod => ⟨Nat.le_of_lt hlt, hmod⟩⟩

/-! ## The Merkle Tree Hash and inclusion proofs, unfolded -/

theorem mth_of_two_le (h : Hasher ε η) {D : List ε} (hD : 2 ≤ D.length) :
    mth h D =
      h.node (mth h (D.take (splitPoint D.length))) (mth h (D.drop (splitPoint D.length))) := by
  obtain ⟨d₀, d₁, rest, rfl⟩ := exists_cons_cons_of_two_le_length hD
  exact mth.eq_3 h d₀ d₁ rest

theorem path_of_lt (h : Hasher ε η) {D : List ε} {m : Nat} (hD : 2 ≤ D.length)
    (hm : m < splitPoint D.length) :
    path h m D =
      path h m (D.take (splitPoint D.length)) ++ [mth h (D.drop (splitPoint D.length))] := by
  obtain ⟨d₀, d₁, rest, rfl⟩ := exists_cons_cons_of_two_le_length hD
  exact (path.eq_3 h m d₀ d₁ rest).trans (ite_eq_left hm)

theorem path_of_ge (h : Hasher ε η) {D : List ε} {m : Nat} (hD : 2 ≤ D.length)
    (hm : splitPoint D.length ≤ m) :
    path h m D =
      path h (m - splitPoint D.length) (D.drop (splitPoint D.length))
        ++ [mth h (D.take (splitPoint D.length))] := by
  obtain ⟨d₀, d₁, rest, rfl⟩ := exists_cons_cons_of_two_le_length hD
  exact (path.eq_3 h m d₀ d₁ rest).trans (ite_eq_right (Nat.not_lt.mpr hm))

/-! ## rustls's evaluation is the specification's -/

/--
With the node inside its level, the walk that rustls implements computes what the loop of
Section 4.3.2 computes, for every proof: the same hash, or failure in the same cases.
-/
theorem walk_eq_evalLoop (h : Hasher ε η) {node last : Nat} (hle : node ≤ last) (r : η)
    (proof : List η) : walk h node last r proof = evalLoop h node last r proof := by
  induction last using Nat.strongRecOn generalizing node r proof with
  | ind last ih =>
    by_cases hlast : last = 0
    · subst hlast
      cases proof with
      | nil => rw [walk_zero_nil, evalLoop, ite_eq_left rfl]
      | cons p rest =>
        rw [walk_zero_of_ne_nil h node r (List.cons_ne_nil p rest), evalLoop, ite_eq_left rfl]
    · by_cases hodd : node % 2 = 1
      · cases proof with
        | nil => rw [walk_left_nil h hlast hodd, evalLoop, ite_eq_right hlast]
        | cons p rest =>
          have hcond : node % 2 = 1 ∨ node = last := Or.inl hodd
          rw [walk_left h hlast hodd, evalLoop, ite_eq_right hlast, ite_eq_left hcond,
            shiftToOdd_of_odd node hodd last]
          exact ih (last / 2) (by omega) (by omega) _ _
      · have heven : node % 2 = 0 := by omega
        by_cases hlt : node < last
        · cases proof with
          | nil => rw [walk_right_nil h heven hlt, evalLoop, ite_eq_right hlast]
          | cons p rest =>
            have hcond : ¬(node % 2 = 1 ∨ node = last) := by omega
            rw [walk_right h heven hlt, evalLoop, ite_eq_right hlast, ite_eq_right hcond]
            exact ih (last / 2) (by omega) (by omega) _ _
        · have hnode : node = last := by omega
          subst hnode
          cases proof with
          | nil =>
            have hhalf : node / 2 ≠ 0 := by omega
            rw [walk_none h heven (Nat.le_refl node),
              ih (node / 2) (by omega) (Nat.le_refl (node / 2)), evalLoop, ite_eq_right hhalf,
              evalLoop, ite_eq_right hlast]
          | cons p rest =>
            have hcond : node % 2 = 1 ∨ node = node := Or.inr rfl
            have hsnd := shiftToOdd_snd_le node node node
            have hfst := shiftToOdd_fst_le_snd node (Nat.le_refl node)
            rw [walk_self_cons h hlast (Nat.le_refl node), evalLoop, ite_eq_right hlast,
              ite_eq_left hcond]
            exact ih _ (by omega) (by omega) _ _

/-- rustls's evaluation of a subtree inclusion proof is that of Section 4.3.2. -/
theorem evaluateByWalk_eq_evaluate (h : Hasher ε η) (start stop index : Nat) (entryHash : η)
    (proof : List η) :
    evaluateByWalk h start stop index entryHash proof =
      evaluate h start stop index entryHash proof := by
  unfold evaluateByWalk evaluate
  by_cases hcond : ValidSubtree start stop ∧ start ≤ index ∧ index < stop
  · have hle : index - start ≤ stop - start - 1 := by omega
    rw [ite_eq_left hcond, ite_eq_left hcond]
    exact walk_eq_evalLoop h hle entryHash proof
  · rw [ite_eq_right hcond, ite_eq_right hcond]

/-! ## How an evaluation divides at the top of a tree -/

/-- Without hashes to take, only a tree of one entry evaluates. -/
theorem walk_nil_of_ne_zero (h : Hasher ε η) {node last : Nat} (hle : node ≤ last)
    (hlast : last ≠ 0) (r : η) : walk h node last r [] = none := by
  rw [walk_eq_evalLoop h hle, evalLoop, ite_eq_right hlast]

/-- `walk_split_left` for a level that ends at `last`, with the split point written as `2 ^ j`. -/
theorem walk_append_left (h : Hasher ε η) (j : Nat) {m last : Nat} (hm : m < 2 ^ j)
    (hlo : 2 ^ j ≤ last) (hhi : last < 2 ^ (j + 1)) (r : η) (q : List η) (p : η) :
    walk h m last r (q ++ [p]) = (walk h m (2 ^ j - 1) r q).map (fun x => h.node x p) := by
  induction j generalizing m last r q with
  | zero =>
    obtain rfl : m = 0 := by omega
    obtain rfl : last = 1 := by omega
    cases q with
    | nil =>
      rw [List.nil_append, walk_right h (node := 0) (last := 1) rfl (by decide)]
      change walk h 0 0 (h.node r p) [] = (walk h 0 0 r []).map (fun x => h.node x p)
      rw [walk_zero_nil, walk_zero_nil, Option.map_some]
    | cons a q =>
      rw [List.cons_append, walk_right h (node := 0) (last := 1) rfl (by decide)]
      change walk h 0 0 (h.node r a) (q ++ [p]) =
        (walk h 0 0 r (a :: q)).map (fun x => h.node x p)
      rw [walk_zero_of_ne_nil h 0 _ (List.concat_ne_nil p q),
        walk_zero_of_ne_nil h 0 _ (List.cons_ne_nil a q), Option.map_none]
  | succ j ih =>
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := Nat.pow_succ'
    have hpow' : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := Nat.pow_succ'
    have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
    have hlast : last ≠ 0 := by omega
    have hlast' : 2 ^ (j + 1) - 1 ≠ 0 := by omega
    have hhalf : (2 ^ (j + 1) - 1) / 2 = 2 ^ j - 1 := by omega
    have hup : m / 2 ≤ last / 2 := by omega
    have hup0 : last / 2 ≠ 0 := by omega
    have hm' : m ≤ 2 ^ (j + 1) - 1 := by omega
    by_cases hodd : m % 2 = 1
    · cases q with
      | nil =>
        rw [List.nil_append, walk_left h hlast hodd, walk_nil_of_ne_zero h hup hup0,
          walk_nil_of_ne_zero h hm' hlast', Option.map_none]
      | cons a q =>
        rw [List.cons_append, walk_left h hlast hodd, walk_left h hlast' hodd, hhalf]
        exact ih (by omega) (by omega) (by omega) _ _
    · have heven : m % 2 = 0 := by omega
      have hlt : m < last := by omega
      have hlt' : m < 2 ^ (j + 1) - 1 := by omega
      cases q with
      | nil =>
        rw [List.nil_append, walk_right h heven hlt, walk_nil_of_ne_zero h hup hup0,
          walk_nil_of_ne_zero h hm' hlast', Option.map_none]
      | cons a q =>
        rw [List.cons_append, walk_right h heven hlt, walk_right h heven hlt', hhalf]
        exact ih (by omega) (by omega) (by omega) _ _

/-- `walk_split_right` for a level that ends at `2 ^ j + last`, with the split point `2 ^ j`. -/
theorem walk_append_right (h : Hasher ε η) (j : Nat) {m last : Nat} (hm : m ≤ last)
    (hlast : last < 2 ^ j) (r : η) (q : List η) (p : η) :
    walk h (2 ^ j + m) (2 ^ j + last) r (q ++ [p]) =
      (walk h m last r q).map (fun x => h.node p x) := by
  induction j generalizing m last r q with
  | zero =>
    obtain rfl : last = 0 := by omega
    obtain rfl : m = 0 := by omega
    rw [Nat.pow_zero, Nat.add_zero]
    cases q with
    | nil =>
      rw [List.nil_append, walk_left h (node := 1) (last := 1) (by decide) rfl]
      change walk h 0 0 (h.node p r) [] = (walk h 0 0 r []).map (fun x => h.node p x)
      rw [walk_zero_nil, walk_zero_nil, Option.map_some]
    | cons a q =>
      rw [List.cons_append, walk_left h (node := 1) (last := 1) (by decide) rfl]
      change walk h 0 0 (h.node a r) (q ++ [p]) =
        (walk h 0 0 r (a :: q)).map (fun x => h.node p x)
      rw [walk_zero_of_ne_nil h 0 _ (List.concat_ne_nil p q),
        walk_zero_of_ne_nil h 0 _ (List.cons_ne_nil a q), Option.map_none]
  | succ j ih =>
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := Nat.pow_succ'
    have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
    have hbig : 2 ^ (j + 1) + last ≠ 0 := by omega
    have hnode : (2 ^ (j + 1) + m) / 2 = 2 ^ j + m / 2 := by omega
    have hhalf : (2 ^ (j + 1) + last) / 2 = 2 ^ j + last / 2 := by omega
    have hup : 2 ^ j + m / 2 ≤ 2 ^ j + last / 2 := by omega
    have hup0 : 2 ^ j + last / 2 ≠ 0 := by omega
    by_cases hodd : m % 2 = 1
    · have hodd' : (2 ^ (j + 1) + m) % 2 = 1 := by omega
      have hlast0 : last ≠ 0 := by omega
      cases q with
      | nil =>
        rw [List.nil_append, walk_left h hbig hodd', hnode, hhalf,
          walk_nil_of_ne_zero h hup hup0, walk_nil_of_ne_zero h hm hlast0, Option.map_none]
      | cons a q =>
        rw [List.cons_append, walk_left h hbig hodd', walk_left h hlast0 hodd, hnode, hhalf]
        exact ih (by omega) (by omega) _ _
    · have heven : m % 2 = 0 := by omega
      have heven' : (2 ^ (j + 1) + m) % 2 = 0 := by omega
      by_cases hlt : m < last
      · have hlt' : 2 ^ (j + 1) + m < 2 ^ (j + 1) + last := by omega
        have hlast0 : last ≠ 0 := by omega
        cases q with
        | nil =>
          rw [List.nil_append, walk_right h heven' hlt', hnode, hhalf,
            walk_nil_of_ne_zero h hup hup0, walk_nil_of_ne_zero h hm hlast0, Option.map_none]
        | cons a q =>
          rw [List.cons_append, walk_right h heven' hlt', walk_right h heven hlt, hnode,
            hhalf]
          exact ih (by omega) (by omega) _ _
      · have hlm : last ≤ m := by omega
        have hlm' : 2 ^ (j + 1) + last ≤ 2 ^ (j + 1) + m := by omega
        rw [walk_none h heven' hlm', walk_none h heven hlm, hnode, hhalf]
        exact ih (by omega) (by omega) _ _

/--
For an entry in the left child of the root of a tree of `n` entries: the last hash of the
proof is the hash of the right child, and the rest is a proof in the left child.
-/
theorem walk_split_left (h : Hasher ε η) {n m : Nat} (hn : 2 ≤ n) (hm : m < splitPoint n)
    (r : η) (q : List η) (p : η) :
    walk h m (n - 1) r (q ++ [p]) =
      (walk h m (splitPoint n - 1) r q).map (fun x => h.node x p) := by
  obtain ⟨j, hj, hlo, hhi⟩ := splitPoint_eq_two_pow hn
  rw [hj] at hm ⊢
  exact walk_append_left h j hm (by omega) (by omega) r q p

/--
For an entry in the right child of the root of a tree of `n` entries: the last hash of the
proof is the hash of the left child, and the rest is a proof in the right child.
-/
theorem walk_split_right (h : Hasher ε η) {n m : Nat} (hn : 2 ≤ n) (hm : splitPoint n ≤ m)
    (hmn : m < n) (r : η) (q : List η) (p : η) :
    walk h m (n - 1) r (q ++ [p]) =
      (walk h (m - splitPoint n) (n - splitPoint n - 1) r q).map (fun x => h.node p x) := by
  obtain ⟨j, hj, hlo, hhi⟩ := splitPoint_eq_two_pow hn
  rw [hj] at hm ⊢
  have hnode : 2 ^ j + (m - 2 ^ j) = m := by omega
  have hlast : 2 ^ j + (n - 2 ^ j - 1) = n - 1 := by omega
  have hsplit := walk_append_right h j (m := m - 2 ^ j) (last := n - 2 ^ j - 1) (by omega)
    (by omega) r q p
  rw [hnode, hlast] at hsplit
  exact hsplit

/-! ## Completeness -/

/-- `walk_path` by the number `n` of entries of `D`, for an entry that `D[m]?` names. -/
theorem walk_path_of_length (h : Hasher ε η) (n : Nat) (D : List ε) (hn : D.length = n)
    (m : Nat) (d : ε) (hd : D[m]? = some d) :
    walk h m (n - 1) (h.leaf d) (path h m D) = some (mth h D) := by
  induction n using Nat.strongRecOn generalizing D m with
  | ind n ih =>
    subst hn
    obtain ⟨hm, -⟩ := List.getElem?_eq_some_iff.mp hd
    by_cases hD : 2 ≤ D.length
    · have hlt := splitPoint_lt hD
      have hpos := splitPoint_pos hD
      by_cases hmk : m < splitPoint D.length
      · have ihl := ih (splitPoint D.length) hlt (D.take (splitPoint D.length))
          (List.length_take_of_le (Nat.le_of_lt hlt)) m
          ((List.getElem?_take_of_lt hmk).trans hd)
        rw [path_of_lt h hD hmk, walk_split_left h hD hmk, ihl, Option.map_some,
          mth_of_two_le h hD]
      · have hkm : splitPoint D.length ≤ m := Nat.le_of_not_lt hmk
        have hdrop : (D.drop (splitPoint D.length))[m - splitPoint D.length]? = some d := by
          rw [List.getElem?_drop, Nat.add_sub_of_le hkm]
          exact hd
        have ihr := ih (D.length - splitPoint D.length) (by omega)
          (D.drop (splitPoint D.length)) List.length_drop (m - splitPoint D.length) hdrop
        rw [path_of_ge h hD hkm, walk_split_right h hD hkm hm, ihr, Option.map_some,
          mth_of_two_le h hD]
    · obtain ⟨d', rfl⟩ := List.length_eq_one_iff.mp (by omega : D.length = 1)
      obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
      rw [List.getElem?_cons_zero] at hd
      obtain rfl : d' = d := Option.some.inj hd
      rw [path, mth]
      exact walk_zero_nil h 0 (h.leaf d')

/--
The inclusion proof of RFC 9162 for entry `m` of `D` evaluates to the Merkle Tree Hash of `D`.
-/
theorem walk_path (h : Hasher ε η) (D : List ε) (m : Nat) (hm : m < D.length) :
    walk h m (D.length - 1) (h.leaf D[m]) (path h m D) = some (mth h D) := by
  have hd : D[m]? = some D[m] := List.getElem?_eq_getElem hm
  exact walk_path_of_length h D.length D rfl m D[m] hd

/--
Every subtree inclusion proof built as Section 4.3 says evaluates, by the procedure of
Section 4.3.2, to the hash of its subtree.
-/
theorem evaluate_subtreePath (h : Hasher ε η) (D : List ε) {start stop index : Nat}
    (hvalid : ValidSubtree start stop) (hstart : start ≤ index) (hindex : index < stop)
    (hstop : stop ≤ D.length) :
    evaluate h start stop index (h.leaf (D[index]'(Nat.lt_of_lt_of_le hindex hstop)))
        (subtreePath h D start stop index) =
      some (subtreeHash h D start stop) := by
  have hcond : ValidSubtree start stop ∧ start ≤ index ∧ index < stop :=
    ⟨hvalid, hstart, hindex⟩
  have hi : index - start < stop - start := by omega
  have hle : index - start ≤ stop - start - 1 := by omega
  have hd : (slice D start stop)[index - start]? =
      some (D[index]'(Nat.lt_of_lt_of_le hindex hstop)) := by
    rw [getElem?_slice D hi, Nat.add_sub_of_le hstart]
    exact List.getElem?_eq_getElem _
  have hwalk := walk_path_of_length h (stop - start) (slice D start stop)
    (length_slice start hstop) (index - start) _ hd
  rw [walk_eq_evalLoop h hle] at hwalk
  rw [evaluate, ite_eq_left hcond]
  exact hwalk

/-! ## Soundness -/

/-- Two different pairs of hashes that hash to the same node: a collision in the hash. -/
def NodeCollision (h : Hasher ε η) : Prop :=
  ∃ a b c d, (a, b) ≠ (c, d) ∧ h.node a b = h.node c d

/-- Two different entries with the same leaf hash: a collision in the hash. -/
def LeafCollision (h : Hasher ε η) : Prop :=
  ∃ a b, a ≠ b ∧ h.leaf a = h.leaf b

/-- `walk_sound` by the number `n` of entries of `D`, with the entry named by `D[m]?`. -/
theorem walk_sound_of_length (h : Hasher ε η) (n : Nat) (D : List ε) (hn : D.length = n)
    (m : Nat) (hm : m < n) (x : η) (proof : List η)
    (heval : walk h m (n - 1) x proof = some (mth h D)) :
    (∃ d, D[m]? = some d ∧ x = h.leaf d ∧ proof = path h m D) ∨ NodeCollision h := by
  induction n using Nat.strongRecOn generalizing D m x proof with
  | ind n ih =>
    subst hn
    by_cases hD : 2 ≤ D.length
    · have hlt := splitPoint_lt hD
      have hpos := splitPoint_pos hD
      rcases List.eq_nil_or_concat proof with rfl | ⟨q, p, rfl⟩
      · have hle : m ≤ D.length - 1 := by omega
        have hlast : D.length - 1 ≠ 0 := by omega
        rw [walk_nil_of_ne_zero h hle hlast] at heval
        contradiction
      · rw [List.concat_eq_append] at heval ⊢
        rw [mth_of_two_le h hD] at heval
        by_cases hmk : m < splitPoint D.length
        · rw [walk_split_left h hD hmk] at heval
          obtain ⟨y, hy, hnode⟩ := Option.map_eq_some_iff.mp heval
          by_cases hpair : (y, p) =
              (mth h (D.take (splitPoint D.length)), mth h (D.drop (splitPoint D.length)))
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
            rcases ih (splitPoint D.length) hlt (D.take (splitPoint D.length))
                (List.length_take_of_le (Nat.le_of_lt hlt)) m hmk x q hy with
              ⟨d, hd, hx, rfl⟩ | hcollision
            · exact Or.inl ⟨d, (List.getElem?_take_of_lt hmk).symm.trans hd, hx,
                (path_of_lt h hD hmk).symm⟩
            · exact Or.inr hcollision
          · exact Or.inr ⟨y, p, _, _, hpair, hnode⟩
        · have hkm : splitPoint D.length ≤ m := Nat.le_of_not_lt hmk
          rw [walk_split_right h hD hkm hm] at heval
          obtain ⟨y, hy, hnode⟩ := Option.map_eq_some_iff.mp heval
          by_cases hpair : (p, y) =
              (mth h (D.take (splitPoint D.length)), mth h (D.drop (splitPoint D.length)))
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
            rcases ih (D.length - splitPoint D.length) (by omega)
                (D.drop (splitPoint D.length)) List.length_drop (m - splitPoint D.length)
                (by omega) x q hy with
              ⟨d, hd, hx, rfl⟩ | hcollision
            · rw [List.getElem?_drop, Nat.add_sub_of_le hkm] at hd
              exact Or.inl ⟨d, hd, hx, (path_of_ge h hD hkm).symm⟩
            · exact Or.inr hcollision
          · exact Or.inr ⟨p, y, _, _, hpair, hnode⟩
    · obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp (by omega : D.length = 1)
      obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
      change walk h 0 0 x proof = some (mth h [d]) at heval
      cases proof with
      | nil =>
        rw [walk_zero_nil, mth] at heval
        have hpath : [] = path h 0 [d] := by rw [path]
        exact Or.inl ⟨d, List.getElem?_cons_zero, Option.some.inj heval, hpath⟩
      | cons p rest =>
        rw [walk_zero_of_ne_nil h 0 x (List.cons_ne_nil p rest)] at heval
        contradiction

/--
If a proof for position `m` evaluates from `x` to the Merkle Tree Hash of `D`, then `x` is the
hash of entry `m` of `D` and the proof is the one RFC 9162 defines, or the hashes met on the
way hold a collision.
-/
theorem walk_sound (h : Hasher ε η) (D : List ε) (m : Nat) (hm : m < D.length) (x : η)
    (proof : List η) (heval : walk h m (D.length - 1) x proof = some (mth h D)) :
    (x = h.leaf D[m] ∧ proof = path h m D) ∨ NodeCollision h := by
  rcases walk_sound_of_length h D.length D rfl m hm x proof heval with
    ⟨d, hd, hx, hproof⟩ | hcollision
  · obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hd
    exact Or.inl ⟨hx, hproof⟩
  · exact Or.inr hcollision

/--
If a subtree inclusion proof for entry `index`, with hash `entryHash`, evaluates by the
procedure of Section 4.3.2 to the hash of the subtree `[start, stop)` of the tree over `D`,
then `entryHash` is the hash of entry `index` of `D` and the proof is the one Section 4.3
defines, or there is a collision in the hash.
-/
theorem evaluate_sound (h : Hasher ε η) (D : List ε) {start stop index : Nat}
    (hstop : stop ≤ D.length) (entryHash : η) (proof : List η)
    (heval : evaluate h start stop index entryHash proof = some (subtreeHash h D start stop)) :
    (∃ d, D[index]? = some d ∧ entryHash = h.leaf d ∧
        proof = subtreePath h D start stop index) ∨
      NodeCollision h := by
  rw [evaluate] at heval
  by_cases hcond : ValidSubtree start stop ∧ start ≤ index ∧ index < stop
  · have hstart : start ≤ index := hcond.2.1
    have hi : index - start < stop - start := by omega
    have hle : index - start ≤ stop - start - 1 := by omega
    rw [ite_eq_left hcond, ← walk_eq_evalLoop h hle] at heval
    rcases walk_sound_of_length h (stop - start) (slice D start stop)
        (length_slice start hstop) (index - start) hi entryHash proof heval with
      ⟨d, hd, hentry, hproof⟩ | hcollision
    · rw [getElem?_slice D hi, Nat.add_sub_of_le hstart] at hd
      exact Or.inl ⟨d, hd, hentry, hproof⟩
    · exact Or.inr hcollision
  · rw [ite_eq_right hcond] at heval
    contradiction

/--
What a relying party learns from an inclusion proof. If the proof evaluates, from the hash of
an entry `e`, to the hash of the subtree `[start, stop)` of a log `D`, then `e` is entry
`index` of that log, or there is a collision in the hash.

The shape of the tree is fixed by `start`, `stop` and `index`, so this does not rest on leaf
hashes and node hashes being told apart.
-/
theorem evaluate_sound_entry (h : Hasher ε η) (D : List ε) {start stop index : Nat}
    (hstop : stop ≤ D.length) (e : ε) (proof : List η)
    (heval : evaluate h start stop index (h.leaf e) proof =
      some (subtreeHash h D start stop)) :
    D[index]? = some e ∨ LeafCollision h ∨ NodeCollision h := by
  rcases evaluate_sound h D hstop (h.leaf e) proof heval with ⟨d, hd, hleaf, -⟩ | hcollision
  · by_cases hentry : e = d
    · exact Or.inl (hentry ▸ hd)
    · exact Or.inr (Or.inl ⟨e, d, hentry, hleaf⟩)
  · exact Or.inr (Or.inr hcollision)

end Mtc
