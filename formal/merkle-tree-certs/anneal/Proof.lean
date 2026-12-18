/-
The proof that the functions of `rustls/src/webpki/mtc/index.rs`, as rustc compiles them, meet
`Spec.specs`.

Anneal's symbolic executor runs the body of each function on symbolic arguments. It gives the
tree of the paths through the body, and for each path the value returned, as an expression
over the arguments. This file evaluates those expressions for arguments that are `u64`s and
finds the functions of `Model`, which `Model` shows to compute what the specification asks.
-/
module
prelude
public import Expected
import Model
import Init.Omega
import Init.RCases
import Init.Data.BitVec.Bootstrap
import Init.Data.Nat.Bitwise.Lemmas
import Anneal.MirSymExec.SymTree

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirTotal
open Anneal.MirSymExec Anneal.MirSymExecCall Anneal.MirSymExec.SymTree

/-! ## The value of a symbolic `u64` expression -/

/-- The scalar of the Rust `u64` of value `n`. -/
abbrev U (n : Nat) : ScalarVal := ⟨.i64, false, BitVec.ofNat 128 n⟩

/-- Under `env`, `e` evaluates to the `u64` of value `n`. -/
def EvalsTo (env : SymEnv) (e : SymScalar) (n : Nat) : Prop :=
  e.eval env = U n ∧ n < 2 ^ 64

/-- The bits of the `u64` of value `n` are the number `n`. -/
theorem toNat_u64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 128 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; omega

/-- The bits of a `u64` are within the range of the type. -/
theorem toNat_u64_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 128 n).toNat < intWidthModulus .i64 := by
  rw [toNat_u64 h]; exact h

/-- A variable that `env` binds to the `u64` of value `n` evaluates to `n`. -/
theorem EvalsTo.var {env : SymEnv} {i n : Nat} (he : env i = Spec.u64 n) (h : n < 2 ^ 64) :
    EvalsTo env (.var i .i64 false) n := by
  have hv := symScalar_var_eval (env := env) (id := i) (w := .i64) (s := false)
    (by rw [he]; exact checkVal_scalar_of_toNat_lt (toNat_u64_lt h))
  rw [he] at hv
  exact ⟨Val.scalar.inj hv, h⟩

/-- A `u64` literal evaluates to its value. -/
theorem EvalsTo.lit {env : SymEnv} {n : Nat} (h : n < 2 ^ 64) : EvalsTo env (.lit (U n)) n := by
  refine ⟨?_, h⟩
  show (⟨.i64, false, truncateBitsComp .i64 (BitVec.ofNat 128 n)⟩ : ScalarVal) = U n
  rw [truncateBitsComp_eq, truncateBits_of_toNat_lt (toNat_u64_lt h)]

/-- A binary operation evaluates to `c`, if `evalBinOp` takes the values of its sides to `c`. -/
theorem EvalsTo.binOp {env : SymEnv} {op : BinOp} {l r : SymScalar} {a b c : Nat}
    (hl : EvalsTo env l a) (hr : EvalsTo env r b) (hc : c < 2 ^ 64)
    (h : evalBinOp op (.scalar (U a)) (.scalar (U b)) = .ok (.scalar (U c))) :
    EvalsTo env (.binOp op l r) c := by
  refine ⟨?_, hc⟩
  show (match evalBinOpComp op (.scalar (l.eval env)) (.scalar (r.eval env)) with
    | .ok (.scalar sv) => sv
    | _ => _) = U c
  rw [hl.1, hr.1, evalBinOpComp_eq, h]

/-- `l & r` evaluates to the bitwise and of the values of `l` and `r`. -/
theorem EvalsTo.bitAnd {env : SymEnv} {l r : SymScalar} {a b : Nat}
    (hl : EvalsTo env l a) (hr : EvalsTo env r b) :
    EvalsTo env (.binOp .bitAnd l r) (a &&& b) := by
  have hc : a &&& b < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left hl.2
  refine .binOp hl hr hc ?_
  rw [evalBinOp_bitAnd_eq .i64 false _ _ (toNat_u64_lt hl.2) (toNat_u64_lt hr.2),
    toNat_u64 hl.2, toNat_u64 hr.2]
  exact congrArg (fun bits => Except.ok (Val.scalar ⟨.i64, false, bits⟩))
    (truncateBits_of_toNat_lt (toNat_u64_lt hc))

/-- `l | r` evaluates to the bitwise or of the values of `l` and `r`. -/
theorem EvalsTo.bitOr {env : SymEnv} {l r : SymScalar} {a b : Nat}
    (hl : EvalsTo env l a) (hr : EvalsTo env r b) :
    EvalsTo env (.binOp .bitOr l r) (a ||| b) := by
  have hc : a ||| b < 2 ^ 64 := Nat.or_lt_two_pow hl.2 hr.2
  refine .binOp hl hr hc ?_
  rw [evalBinOp_bitOr_eq .i64 false _ _ (toNat_u64_lt hl.2) (toNat_u64_lt hr.2),
    toNat_u64 hl.2, toNat_u64 hr.2]
  exact congrArg (fun bits => Except.ok (Val.scalar ⟨.i64, false, bits⟩))
    (truncateBits_of_toNat_lt (toNat_u64_lt hc))

/-- `l - r` evaluates to the difference of the values of `l` and `r`, when it does not wrap. -/
theorem EvalsTo.sub {env : SymEnv} {l r : SymScalar} {a b : Nat}
    (hl : EvalsTo env l a) (hr : EvalsTo env r b) (hba : b ≤ a) :
    EvalsTo env (.binOp .sub l r) (a - b) := by
  have ha := hl.2
  refine .binOp hl hr (by omega) ?_
  rw [evalBinOp_sub_unsigned_eq .i64 (toNat_u64_lt hl.2) (toNat_u64_lt hr.2),
    toNat_u64 hl.2, toNat_u64 hr.2]
  show Except.ok (Val.scalar (U ((a + (2 ^ 64 - b)) % 2 ^ 64))) = _
  rw [show (a + (2 ^ 64 - b)) % 2 ^ 64 = a - b by omega]

/-- `l >> k`, for a literal `k < 64` of type `i32` or `u32`, evaluates to the shifted value. -/
theorem EvalsTo.shr {env : SymEnv} {l : SymScalar} {a k : Nat} {s : Bool}
    (hl : EvalsTo env l a) (hk : k < 64) :
    EvalsTo env (.shift .shr l (.lit ⟨.i32, s, BitVec.ofNat 128 k⟩)) (a >>> k) := by
  have hkN : (BitVec.ofNat 128 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  have hk32 : (BitVec.ofNat 128 k).toNat < intWidthModulus .i32 := by
    rw [hkN]; show k < 2 ^ 32; omega
  have hdec : decodeScalar ⟨.i32, s, BitVec.ofNat 128 k⟩ =
      Int.ofNat (BitVec.ofNat 128 k).toNat := by
    cases s
    · exact decodeScalar_unsigned_of_lt hk32
    · exact decodeScalar_signed_of_lt_half (by rw [hkN]; show k < 2 ^ 31; omega)
  refine ⟨?_, Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hl.2⟩
  show (match evalBinOpComp .shr (.scalar (l.eval env))
      (.scalar ⟨.i32, s, truncateBitsComp .i32 (BitVec.ofNat 128 k)⟩) with
    | .ok (.scalar sv) => sv
    | _ => _) = U (a >>> k)
  rw [hl.1, truncateBitsComp_eq, truncateBits_of_toNat_lt hk32, evalBinOpComp_eq,
    evalBinOp_shr_unsigned_of_decode_eq .i64 .i32 s (toNat_u64_lt hl.2) hdec,
    toNat_u64 hl.2, hkN]
  show U (a >>> (k % 64)) = _
  rw [Nat.mod_eq_of_lt hk]

/-- `l as u16` evaluates to the `u16` of the low 16 bits of the value of `l`. -/
theorem eval_cast_u16 {env : SymEnv} {l : SymScalar} {a : Nat} (hl : EvalsTo env l a) :
    Val.scalar ((SymScalar.cast .i16 false l).eval env) = Spec.u16 (a % 2 ^ 16) := by
  show Val.scalar (match evalIntToIntCastComp (.scalar (l.eval env)) (.int .i16 false) with
    | .ok (.scalar sv) => sv
    | _ => _) = _
  rw [hl.1, evalIntToIntCastComp_eq, evalIntToIntCast_unsigned, toNat_u64 hl.2]
  show Spec.u16 (a % 2 ^ 64 % 2 ^ 16) = _
  rw [Nat.mod_eq_of_lt hl.2]

/--
A comparison of `u64`s evaluates to `f` of the integers their values are, if `evalBinOp`
compares them by `f`.
-/
theorem eval_cmp {env : SymEnv} {op : BinOp} {l r : SymScalar} {a b : Nat}
    (f : Int → Int → Bool) (hl : EvalsTo env l a) (hr : EvalsTo env r b)
    (h : evalBinOp op (.scalar (U a)) (.scalar (U b)) =
      .ok (.bool (f (decodeScalar (U a)) (decodeScalar (U b))))) :
    (SymBool.cmp op l r).eval env = f (Int.ofNat a) (Int.ofNat b) := by
  show (match evalBinOpComp op (.scalar (l.eval env)) (.scalar (r.eval env)) with
    | .ok (.bool b) => b
    | _ => false) = _
  rw [hl.1, hr.1, evalBinOpComp_eq, h, decodeScalar_unsigned_of_lt (toNat_u64_lt hl.2),
    decodeScalar_unsigned_of_lt (toNat_u64_lt hr.2), toNat_u64 hl.2, toNat_u64 hr.2]

/-- `l == r` evaluates to whether the values of `l` and `r` are equal. -/
theorem eval_eq {env : SymEnv} {l r : SymScalar} {a b : Nat}
    (hl : EvalsTo env l a) (hr : EvalsTo env r b) :
    (SymBool.cmp .eq l r).eval env = decide (a = b) :=
  (eval_cmp (· == ·) hl hr (evalBinOp_cmp_eq ..).1).trans
    (decide_eq_decide.mpr ⟨Int.ofNat.inj, congrArg Int.ofNat⟩)

/-- `l >= r` evaluates to whether the value of `l` is at least that of `r`. -/
theorem eval_ge {env : SymEnv} {l r : SymScalar} {a b : Nat}
    (hl : EvalsTo env l a) (hr : EvalsTo env r b) :
    (SymBool.cmp .ge l r).eval env = decide (b ≤ a) :=
  (eval_cmp (fun x y => decide (x ≥ y)) hl hr (evalBinOp_cmp_eq ..).2.2.2.2.2).trans
    (decide_eq_decide.mpr Int.ofNat_le)

/-- `l < r` evaluates to whether the value of `l` is less than that of `r`. -/
theorem eval_lt {env : SymEnv} {l r : SymScalar} {a b : Nat}
    (hl : EvalsTo env l a) (hr : EvalsTo env r b) :
    (SymBool.cmp .lt l r).eval env = decide (a < b) :=
  (eval_cmp (fun x y => decide (x < y)) hl hr (evalBinOp_cmp_eq ..).2.2.1).trans
    (decide_eq_decide.mpr Int.ofNat_lt)

/-- The symbolic `e | (e >> k)`. Rustc gives the literal `k` the type `i32`. -/
def smearSym (e : SymScalar) (k : Nat) : SymScalar :=
  .binOp .bitOr e (.shift .shr e (.lit ⟨.i32, true, BitVec.ofNat 128 k⟩))

/-- The symbolic `low_mask(e)`. -/
def lowMaskSym (e : SymScalar) : SymScalar :=
  smearSym (smearSym (smearSym (smearSym (smearSym (smearSym e 1) 2) 4) 8) 16) 32

/-- `low_mask(e)` evaluates to `Model.lowMask` of the value of `e`. -/
theorem EvalsTo.lowMask {env : SymEnv} {e : SymScalar} {a : Nat} (h : EvalsTo env e a) :
    EvalsTo env (lowMaskSym e) (Model.lowMask a) :=
  have smear {e a k} (h : EvalsTo env e a) (hk : k < 64) :
      EvalsTo env (smearSym e k) (Model.smear a k) := .bitOr h (.shr h hk)
  smear (smear (smear (smear (smear (smear h (by decide)) (by decide)) (by decide))
    (by decide)) (by decide)) (by decide)

/-! ## Arguments -/

/-- The symbolic first argument. -/
def x0 : SymScalar := .var 0 .i64 false

/-- The symbolic second argument. -/
def x1 : SymScalar := .var 1 .i64 false

/-- The valuation under which `x0` is the `u64` of value `a`, and `x1` that of value `b`. -/
def env (a b : Nat) : SymEnv
  | 0 => Spec.u64 a
  | _ => Spec.u64 b

/-- `x0` evaluates to `a`. -/
theorem evalsTo_x0 {a b : Nat} (ha : a < 2 ^ 64) : EvalsTo (env a b) x0 a := .var rfl ha

/-- `x1` evaluates to `b`. -/
theorem evalsTo_x1 {a b : Nat} (hb : b < 2 ^ 64) : EvalsTo (env a b) x1 b := .var rfl hb

/-- The symbolic arguments of a function of one `u64` evaluate to the `u64`. -/
theorem args₁ {a b : Nat} (ha : a < 2 ^ 64) :
    [SymVal.scalar x0].map (SymVal.eval (env a b)) = [Spec.u64 a] :=
  congrArg (fun s => [Val.scalar s]) (evalsTo_x0 ha).1

/-- The symbolic arguments of a function of two `u64`s evaluate to the two. -/
theorem args₂ {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    [SymVal.scalar x0, .scalar x1].map (SymVal.eval (env a b)) = [Spec.u64 a, Spec.u64 b] :=
  congr (congrArg (fun s t => [Val.scalar s, Val.scalar t]) (evalsTo_x0 ha).1) (evalsTo_x1 hb).1

/-- Arguments of types `u64 :: tys` are a `u64` followed by arguments of types `tys`. -/
theorem checkArgsMatch_u64_cons {args : List Val} {tys : List MirTy} :
    checkArgsMatch args (.int .i64 false :: tys) = true ↔
      ∃ a rest, a < 2 ^ 64 ∧ args = Spec.u64 a :: rest ∧ checkArgsMatch rest tys = true := by
  rw [checkArgsMatch_cons_iff]
  constructor
  · rintro ⟨v, rest, rfl, hv, hrest⟩
    obtain ⟨bits, rfl, hbits⟩ := checkVal_int_iff.mp hv
    have hlt : bits.toNat < 2 ^ 64 := by
      rw [← hbits, toNat_truncateBits]
      exact Nat.mod_lt _ (intWidth_modulus_pos .i64)
    exact ⟨bits.toNat, rest, hlt, by rw [Spec.u64, Anneal.PureLift.BvLin.bv_ofNat_toNat], hrest⟩
  · rintro ⟨a, rest, ha, rfl, hrest⟩
    exact ⟨_, _, rfl, checkVal_scalar_of_toNat_lt (toNat_u64_lt ha), hrest⟩

/-- One `u64` is a valid argument list for a function of one `u64`. -/
theorem valid₁ {a : Nat} (ha : a < 2 ^ 64) :
    checkArgsMatch [Spec.u64 a] [.int .i64 false] = true :=
  checkArgsMatch_u64_cons.mpr ⟨a, [], ha, rfl, rfl⟩

/-- Two `u64`s are a valid argument list for a function of two `u64`s. -/
theorem valid₂ {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    checkArgsMatch [Spec.u64 a, Spec.u64 b] [.int .i64 false, .int .i64 false] = true :=
  checkArgsMatch_u64_cons.mpr ⟨a, _, ha, rfl, valid₁ hb⟩

/-! ## From a symbolic run to the specification -/

/--
Body `defId`, called with `args`, returns `ret`: no execution reaches undefined behaviour or a
construct outside the model, none runs forever, and one returns `ret`, as does every one that
ends.
-/
def Runs (defId : DefId) (args : List Val) (ret : Val) : Prop :=
  SatisfiesPost (entryProgForBody Captured.program defId) { args := args }
      (fun out => out = .returned ⟨ret, ⟨[]⟩⟩) ∧
    (¬ Diverges (entryProgForBody Captured.program defId) { args := args }) ∧
    Behavior (entryProgForBody Captured.program defId) { args := args } (.returned ⟨ret, ⟨[]⟩⟩)

/-- Steps given to the symbolic executor: more than any of the functions takes. -/
def fuel : Nat := 200

/--
If the symbolic run of a body gives the tree `t`, and under `env` each path of `t` that can
be taken returns `ret`, then the body, called with the values under `env` of its symbolic
arguments, returns `ret`.
-/
theorem runs_of_tree {defId : DefId} {body : Body} {symArgs : List SymVal} {t : SymPathTree}
    {args : List Val} {ret : Val} (env : SymEnv)
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hTree : symProgExecTree (entryProgForBody Captured.program defId) [] fuel
      (symProgEntry defId body symArgs) = some t)
    (hArgs : symArgs.map (SymVal.eval env) = args)
    (hValid : ValidEntryArgs body args)
    (hHolds : SymTreeHolds (entryProgForBody Captured.program defId) env (fun v => v = ret) t)
    (hAdm : BodyStaticAdmitted Captured.program body = true := by rfl) :
    Runs defId args ret := by
  subst hArgs
  have ⟨_, hBeh, hDiv, hPost⟩ :=
    symProgExecTree_entry_eq_behavior hBody hAdm env hValid hTree hHolds
  exact ⟨hPost _ rfl, hDiv, hBeh⟩

/-- If the body captured under `identity` returns `ret` on `args`, `Spec.Returns` holds of them. -/
theorem Runs.returns {defId : DefId} {body : Body} {args : List Val} {ret : Val}
    {identity : String} (h : Runs defId args ret)
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hId : body.identity = identity) : Spec.Returns Captured.program identity args ret :=
  ⟨defId, body, hBody, hId, h⟩

/-- A body that takes one `u64`, and returns for every one, is verified. -/
theorem bodyVerified₁ {defId : DefId} {body : Body} {pre : List Val → Prop}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hTys : (body.locals.drop 1).take body.argumentCount = [.int .i64 false])
    (h : ∀ {a}, a < 2 ^ 64 → ∃ ret, Runs defId [Spec.u64 a] ret)
    (hAdm : BodyStaticAdmitted Captured.program body = true := by rfl) :
    BodyVerified Captured.program defId body pre := by
  refine ⟨hBody, hAdm, fun args hv _ => ?_⟩
  rw [ValidEntryArgs, hTys] at hv
  obtain ⟨a, _, ha, rfl, hnil⟩ := checkArgsMatch_u64_cons.mp hv
  cases checkArgsMatch_nil_iff.mp hnil
  have ⟨_, hr⟩ := h ha
  exact hr.1.1

/-- A body that takes two `u64`s, and returns for every two, is verified. -/
theorem bodyVerified₂ {defId : DefId} {body : Body} {pre : List Val → Prop}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hTys : (body.locals.drop 1).take body.argumentCount = [.int .i64 false, .int .i64 false])
    (h : ∀ {a b}, a < 2 ^ 64 → b < 2 ^ 64 → ∃ ret, Runs defId [Spec.u64 a, Spec.u64 b] ret)
    (hAdm : BodyStaticAdmitted Captured.program body = true := by rfl) :
    BodyVerified Captured.program defId body pre := by
  refine ⟨hBody, hAdm, fun args hv _ => ?_⟩
  rw [ValidEntryArgs, hTys] at hv
  obtain ⟨a, _, ha, rfl, hrest⟩ := checkArgsMatch_u64_cons.mp hv
  obtain ⟨b, _, hb, rfl, hnil⟩ := checkArgsMatch_u64_cons.mp hrest
  cases checkArgsMatch_nil_iff.mp hnil
  have ⟨_, hr⟩ := h ha hb
  exact hr.1.1

/-! ## The functions -/

set_option maxRecDepth 1024 in
/-- The symbolic run of `is_valid_subtree`, in which the call of `low_mask` is inlined. -/
theorem tree_isValidSubtree :
    symProgExecTree (entryProgForBody Captured.program 0) [] fuel
        (symProgEntry 0 Captured.body_0 [.scalar x0, .scalar x1]) =
      some (.splitBool (.cmp .ge x0 x1)
        (.ret (.bool (.cmp .eq (.binOp .bitAnd x0
          (lowMaskSym (.binOp .sub (.binOp .sub x1 x0) (.lit (U 1))))) (.lit (U 0)))) [])
        (.ret (.bool (.cmp .eq x0 x1)) [])) := rfl

/-- `is_valid_subtree(a, b)` returns `Model.isValidSubtree a b`. -/
theorem isValidSubtree_runs {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Runs 0 [Spec.u64 a, Spec.u64 b] (.bool (Model.isValidSubtree a b)) := by
  have h0 := evalsTo_x0 (b := b) ha
  have h1 := evalsTo_x1 (a := a) hb
  refine runs_of_tree (env a b) rfl tree_isValidSubtree (args₂ ha hb) (valid₂ ha hb)
    ⟨fun h => ⟨rfl, congrArg Val.bool ?_⟩, fun h => ⟨rfl, congrArg Val.bool ?_⟩⟩
  · rw [eval_ge h0 h1, decide_eq_false_iff_not] at h
    rw [Model.isValidSubtree, ite_eq_right h]
    exact eval_eq (.bitAnd h0 (.lowMask (.sub (.sub h1 h0 (by omega)) (.lit (by decide))
      (by omega)))) (.lit (by decide))
  · rw [eval_ge h0 h1, decide_eq_true_iff] at h
    rw [Model.isValidSubtree, ite_eq_left h]
    exact eval_eq h0 h1

/-- The symbolic run of `sibling_on_left`. -/
theorem tree_siblingOnLeft :
    symProgExecTree (entryProgForBody Captured.program 1) [] fuel
        (symProgEntry 1 Captured.body_1 [.scalar x0]) =
      some (.ret (.bool (.cmp .eq (.binOp .bitAnd x0 (.lit (U 1))) (.lit (U 1)))) []) := rfl

/-- `sibling_on_left(a)` returns `Model.siblingOnLeft a`. -/
theorem siblingOnLeft_runs {a : Nat} (ha : a < 2 ^ 64) :
    Runs 1 [Spec.u64 a] (.bool (Model.siblingOnLeft a)) :=
  runs_of_tree (env a 0) rfl tree_siblingOnLeft (args₁ ha) (valid₁ ha)
    ⟨rfl, congrArg Val.bool
      (eval_eq (.bitAnd (evalsTo_x0 ha) (.lit (by decide))) (.lit (by decide)))⟩

/-- The symbolic run of `sibling_on_right`. -/
theorem tree_siblingOnRight :
    symProgExecTree (entryProgForBody Captured.program 2) [] fuel
        (symProgEntry 2 Captured.body_2 [.scalar x0, .scalar x1]) =
      some (.splitBool (.cmp .eq (.binOp .bitAnd x0 (.lit (U 1))) (.lit (U 0)))
        (.ret (.conc (.bool false)) [])
        (.ret (.bool (.cmp .lt x0 x1)) [])) := rfl

/-- `sibling_on_right(a, b)` returns `Model.siblingOnRight a b`. -/
theorem siblingOnRight_runs {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Runs 2 [Spec.u64 a, Spec.u64 b] (.bool (Model.siblingOnRight a b)) := by
  have h0 := evalsTo_x0 (b := b) ha
  have hc := eval_eq (.bitAnd h0 (.lit (by decide : 1 < 2 ^ 64))) (.lit (by decide : 0 < 2 ^ 64))
  refine runs_of_tree (env a b) rfl tree_siblingOnRight (args₂ ha hb) (valid₂ ha hb)
    ⟨fun h => ⟨rfl, congrArg Val.bool ?_⟩, fun h => ⟨rfl, congrArg Val.bool ?_⟩⟩
  · rw [Model.siblingOnRight, ← hc, h]
    rfl
  · rw [Model.siblingOnRight, ← hc, h]
    exact eval_lt h0 (evalsTo_x1 hb)

/-- The symbolic run of `entry_index`. -/
theorem tree_entryIndex :
    symProgExecTree (entryProgForBody Captured.program 3) [] fuel
        (symProgEntry 3 Captured.body_3 [.scalar x0]) =
      some (.ret (.scalar (.binOp .bitAnd x0 (.lit (U (2 ^ 48 - 1))))) []) := rfl

/-- `entry_index(a)` returns `Model.entryIndex a`. -/
theorem entryIndex_runs {a : Nat} (ha : a < 2 ^ 64) :
    Runs 3 [Spec.u64 a] (Spec.u64 (Model.entryIndex a)) :=
  runs_of_tree (env a 0) rfl tree_entryIndex (args₁ ha) (valid₁ ha)
    ⟨rfl, congrArg Val.scalar (EvalsTo.bitAnd (evalsTo_x0 ha) (.lit (by decide))).1⟩

/-- The symbolic run of `log_number`. -/
theorem tree_logNumber :
    symProgExecTree (entryProgForBody Captured.program 4) [] fuel
        (symProgEntry 4 Captured.body_4 [.scalar x0]) =
      some (.ret (.scalar (.cast .i16 false
        (.shift .shr x0 (.lit ⟨.i32, false, BitVec.ofNat 128 48⟩)))) []) := rfl

/-- `log_number(a)` returns `Model.logNumber a`. -/
theorem logNumber_runs {a : Nat} (ha : a < 2 ^ 64) :
    Runs 4 [Spec.u64 a] (Spec.u16 (Model.logNumber a)) :=
  runs_of_tree (env a 0) rfl tree_logNumber (args₁ ha) (valid₁ ha)
    ⟨rfl, eval_cast_u16 (.shr (evalsTo_x0 ha) (by decide))⟩

set_option maxRecDepth 1024 in
/-- The symbolic run of `low_mask`. -/
theorem tree_lowMask :
    symProgExecTree (entryProgForBody Captured.program 5) [] fuel
        (symProgEntry 5 Captured.body_5 [.scalar x0]) =
      some (.ret (.scalar (lowMaskSym x0)) []) := rfl

/-- `low_mask(a)` returns `Model.lowMask a`. -/
theorem lowMask_runs {a : Nat} (ha : a < 2 ^ 64) :
    Runs 5 [Spec.u64 a] (Spec.u64 (Model.lowMask a)) :=
  runs_of_tree (env a 0) rfl tree_lowMask (args₁ ha) (valid₁ ha)
    ⟨rfl, congrArg Val.scalar (EvalsTo.lowMask (evalsTo_x0 ha)).1⟩

/-! ## The specification -/

/-- `is_valid_subtree` meets its clause of the specification. -/
theorem isValidSubtree : Spec.isValidSubtree Captured.program := fun _ _ ha hb =>
  ⟨_, (isValidSubtree_runs ha hb).returns rfl rfl, Model.isValidSubtree_iff (by omega)⟩

/-- `sibling_on_left` meets its clause of the specification. -/
theorem siblingOnLeft : Spec.siblingOnLeft Captured.program := fun a ha =>
  ⟨_, (siblingOnLeft_runs ha).returns rfl rfl, Model.siblingOnLeft_iff a⟩

/-- `sibling_on_right` meets its clause of the specification. -/
theorem siblingOnRight : Spec.siblingOnRight Captured.program := fun a b ha hb =>
  ⟨_, (siblingOnRight_runs ha hb).returns rfl rfl, Model.siblingOnRight_iff a b⟩

/-- `log_number` and `entry_index` meet their clause of the specification. -/
theorem serialNumber : Spec.serialNumber Captured.program := fun _ ha =>
  ⟨_, _, (Model.serialNames ha).1, (logNumber_runs ha).returns rfl rfl,
    (entryIndex_runs ha).returns rfl rfl, (Model.serialNames ha).2⟩

/--
The file meets `Spec.specs`: no call of any of its functions, `low_mask` included, reaches
undefined behaviour, and the functions return what `Spec.property` says.
-/
public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, isValidSubtree, siblingOnLeft, siblingOnRight,
    serialNumber⟩
  intro id body found
  rcases id with _ | _ | _ | _ | _ | _ | _ <;> cases found
  · exact bodyVerified₂ rfl rfl fun ha hb => ⟨_, isValidSubtree_runs ha hb⟩
  · exact bodyVerified₁ rfl rfl fun ha => ⟨_, siblingOnLeft_runs ha⟩
  · exact bodyVerified₂ rfl rfl fun ha hb => ⟨_, siblingOnRight_runs ha hb⟩
  · exact bodyVerified₁ rfl rfl fun ha => ⟨_, entryIndex_runs ha⟩
  · exact bodyVerified₁ rfl rfl fun ha => ⟨_, logNumber_runs ha⟩
  · exact bodyVerified₁ rfl rfl fun ha => ⟨_, lowMask_runs ha⟩

end Proof
