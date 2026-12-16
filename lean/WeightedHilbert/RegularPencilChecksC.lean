import Arithmetic.RegularPencilInteger

/-!
# Kernel computations for regular lengths 50 through 55
-/
namespace WeightedHilbert.Regular

set_option maxHeartbeats 800000
set_option maxRecDepth 10000
set_option Elab.async false

theorem finiteTest_50 : finiteTest 50 := by
  unfold finiteTest
  decide +kernel

theorem finiteTest_51 : finiteTest 51 := by
  unfold finiteTest
  decide +kernel

theorem finiteTest_52 : finiteTest 52 := by
  unfold finiteTest
  decide +kernel

theorem finiteTest_53 : finiteTest 53 := by
  unfold finiteTest
  decide +kernel

theorem finiteTest_54 : finiteTest 54 := by
  unfold finiteTest
  decide +kernel

theorem finiteTest_55 : finiteTest 55 := by
  unfold finiteTest
  decide +kernel

end WeightedHilbert.Regular
