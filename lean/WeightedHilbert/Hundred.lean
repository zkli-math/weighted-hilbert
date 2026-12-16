import WeightedHilbert.HundredChecks
import WeightedHilbert.Precision

/-!
# One hundred places of the minimax value

This optional refinement is independent of the sharp upper bound.
-/
noncomputable section
namespace WeightedHilbert
open Pencil.Digits

theorem answer_hundred :
    (31581133491378037656915644462779165875058433949469487034125973901204150571396395545645739239021536452:ℝ) / 10^100
      < answer ∧ answer <
    (31581133491378037656915644462779165875058433949469487034125973901204150571396395545645739239021536453:ℝ) / 10^100 := by
  have h := Pencil.enclose_integers T lo hi Q (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    left_lower right_lower left_upper right_upper
  norm_num [lo,hi,X,Q] at h ⊢
  exact h

end WeightedHilbert
