import Arithmetic.PencilInteger

/-!
# Six integer computations for Section 4

Each Boolean equality is checked by reduction in the Lean kernel.
The soundness proof is separate from these computations.
-/
namespace WeightedHilbert.Pencil

set_option maxHeartbeats 500000
set_option maxRecDepth 10000
set_option Elab.async false

theorem check42_anchor :
    verify true (start 42 (964 * 10^37) endpointNum denominator multiple) 41 = true := by
  decide +kernel

theorem check43_anchor :
    verify true (start 43 (965 * 10^37) endpointNum denominator multiple) 42 = true := by
  decide +kernel

theorem check42_lower :
    verify false (start 42 centerNum lowerNum denominator multiple) 41 = true := by
  decide +kernel

theorem check43_lower :
    verify false (start 43 centerNum lowerNum denominator multiple) 42 = true := by
  decide +kernel

theorem check42_upper :
    verify true (start 42 centerNum (lowerNum + 1) denominator multiple) 41 = true := by
  decide +kernel

theorem check43_upper :
    verify true (start 43 centerNum (lowerNum + 1) denominator multiple) 42 = true := by
  decide +kernel

end WeightedHilbert.Pencil
