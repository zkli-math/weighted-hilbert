import Arithmetic.RegularPencilInteger

/-!
# Kernel computations for regular lengths 43 through 49
-/
namespace WeightedHilbert.Regular

set_option maxHeartbeats 800000
set_option maxRecDepth 10000
set_option Elab.async false

theorem finiteTest_43 : finiteTest 43 := by
  unfold finiteTest
  decide +kernel

theorem finiteTest_44 : finiteTest 44 := by
  unfold finiteTest
  decide +kernel

theorem finiteTest_45 : finiteTest 45 := by
  unfold finiteTest
  decide +kernel

theorem finiteTest_46 : finiteTest 46 := by
  unfold finiteTest
  decide +kernel

theorem finiteTest_47 : finiteTest 47 := by
  unfold finiteTest
  decide +kernel

theorem finiteTest_48 : finiteTest 48 := by
  unfold finiteTest
  decide +kernel

theorem finiteTest_49 : finiteTest 49 := by
  unfold finiteTest
  decide +kernel

end WeightedHilbert.Regular
