import WeightedHilbert.AlgebraicSpan
import WeightedHilbert.LowerBound

/-!
# Algebraicity of the crossing and the sharp constant

This conclusion uses the two active curves and the disjointness of their
diagonal entries. It does not require an explicit resultant.
-/
noncomputable section
namespace WeightedHilbert
open Algebraic

theorem Crossing.algebraic {a μ : ℝ} (h : Crossing a μ) :
    IsAlgebraic ℚ a ∧ IsAlgebraic ℚ μ := by
  obtain ⟨u,hu,hu'⟩ := equation_at_curve (by decide : 0 < 42) h.left
  obtain ⟨v,hv,hv'⟩ := equation_at_curve (by decide : 0 < 43) h.right
  have ha := parameter_mem hu' hv' (Complex.ofReal_ne_zero.mpr h.pos.ne')
    endWeight_ne hu hv
  exact ⟨ofReal_alg ha, ofReal_alg (eigenvalue_mem hu' ha hu)⟩

theorem algebraic_answer : IsAlgebraic ℚ answer := by
  obtain ⟨_,h⟩ := crossing_exists
  exact h.algebraic.2

end WeightedHilbert
