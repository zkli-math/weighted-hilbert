import Arithmetic
import WeightedHilbert.ShareCost
import WeightedHilbert.StrongBranch
import WeightedHilbert.ProfileStability
import WeightedHilbert.Verification
import WeightedHilbert.Algebraic
import WeightedHilbert.KernelBounds
import WeightedHilbert.Twenty
import WeightedHilbert.Patterns
import WeightedHilbert.ExampleFinite
import WeightedHilbert.PairLower
import WeightedHilbert.RegularEntranceCells
import WeightedHilbert.Sawtooth
import WeightedHilbert.SievePeriodic
import WeightedHilbert.Rate
import WeightedHilbert.FiniteMaximum
import WeightedHilbert.CircleRate
import WeightedHilbert.BearingLocalSimple

/-!
# The main results before the two long evaluations

This import contains no native decisions. In particular the lower bound,
the one-profile upper bound, and the reductions of the sharp upper bound
to two explicit Boolean calculations are available independently.
-/
noncomputable section
open ComplexConjugate Finset
namespace WeightedHilbert

theorem Works.increase {c d : ℝ} (hc : Works c) (h : c ≤ d) : Works d := by
  intro ι inst x b hb u
  refine (hc x b hb u).trans (mul_le_mul_of_nonneg_right h ?_)
  exact sum_nonneg fun i _ => div_nonneg (Complex.normSq_nonneg _) (hb.pos i).le

/-- The reduction with no abstract relabelling or implicit weights. -/
theorem exact_of_checks {m : ℕ} {f : Tab.Data.Files} (hr : Regular.verify m = true)
    (ht : Tab.Data.verify f = true) (c : ℝ) :
    Inequality c ↔ answer ≤ c := by
  rw [← works_iff_inequality]
  exact ⟨lower_bound, fun h => Works.increase (optimal_of_checks hr ht).1 h⟩

/-- Both sides hold without either of the large evaluations. -/
theorem elementary_bounds :
    (∀ c : ℝ, Inequality c → answer ≤ c) ∧ Inequality (10.018 / Real.pi) :=
  ⟨fun _ h => lower_bound (works_iff_inequality.mpr h),
    works_iff_inequality.mp works_10018_div_pi⟩

end WeightedHilbert
