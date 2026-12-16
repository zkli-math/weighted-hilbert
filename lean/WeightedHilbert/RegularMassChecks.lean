import Arithmetic.RegularMassData

/-!
# Residual tests at the twenty-three regular lengths

Each comparison is reduced in the Lean kernel.
-/
namespace WeightedHilbert.Regular

set_option maxHeartbeats 500000
set_option maxRecDepth 12000
set_option Elab.async false

theorem massTest_33 : massTest 33 = true := by decide +kernel
theorem massTest_34 : massTest 34 = true := by decide +kernel
theorem massTest_35 : massTest 35 = true := by decide +kernel
theorem massTest_36 : massTest 36 = true := by decide +kernel
theorem massTest_37 : massTest 37 = true := by decide +kernel
theorem massTest_38 : massTest 38 = true := by decide +kernel
theorem massTest_39 : massTest 39 = true := by decide +kernel
theorem massTest_40 : massTest 40 = true := by decide +kernel
theorem massTest_41 : massTest 41 = true := by decide +kernel
theorem massTest_42 : massTest 42 = true := by decide +kernel
theorem massTest_43 : massTest 43 = true := by decide +kernel
theorem massTest_44 : massTest 44 = true := by decide +kernel
theorem massTest_45 : massTest 45 = true := by decide +kernel
theorem massTest_46 : massTest 46 = true := by decide +kernel
theorem massTest_47 : massTest 47 = true := by decide +kernel
theorem massTest_48 : massTest 48 = true := by decide +kernel
theorem massTest_49 : massTest 49 = true := by decide +kernel
theorem massTest_50 : massTest 50 = true := by decide +kernel
theorem massTest_51 : massTest 51 = true := by decide +kernel
theorem massTest_52 : massTest 52 = true := by decide +kernel
theorem massTest_53 : massTest 53 = true := by decide +kernel
theorem massTest_54 : massTest 54 = true := by decide +kernel
theorem massTest_55 : massTest 55 = true := by decide +kernel

end WeightedHilbert.Regular
