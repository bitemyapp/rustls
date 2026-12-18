/-
The axioms that each theorem stated in `Mtc.Theorems` depends on.

Run with `lake env lean Mtc/Audit.lean`. Nothing imports this file.
-/
import Mtc.Theorems

#print axioms Mtc.validSubtree_zero
#print axioms Mtc.validSubtree_self
#print axioms Mtc.bitCeil_eq_two_pow_bitWidth
#print axioms Mtc.validSubtree_iff_lowBits
#print axioms Mtc.mth_of_two_le
#print axioms Mtc.path_of_lt
#print axioms Mtc.path_of_ge
#print axioms Mtc.walk_eq_evalLoop
#print axioms Mtc.evaluateByWalk_eq_evaluate
#print axioms Mtc.walk_nil_of_ne_zero
#print axioms Mtc.walk_split_left
#print axioms Mtc.walk_split_right
#print axioms Mtc.walk_path
#print axioms Mtc.evaluate_subtreePath
#print axioms Mtc.walk_sound
#print axioms Mtc.evaluate_sound
#print axioms Mtc.evaluate_sound_entry
