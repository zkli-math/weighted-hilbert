import Arithmetic.RegularVerification

/-!
# Evaluation of the regular-string certificate

This uses the Lean compiler to evaluate the Boolean expression. In
particular, the masses are those of the independently checked residual
calculation. The soundness proof for this test uses no compiled evaluation.
-/

namespace WeightedHilbert.Regular

set_option maxHeartbeats 0 in
theorem verified : verify 64 = true := by native_decide

end WeightedHilbert.Regular
