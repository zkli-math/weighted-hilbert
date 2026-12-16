import WeightedHilbert.LowerBound
import WeightedHilbert.OneProfile
import WeightedHilbert.Warmup

/-!
# Two unconditional estimates with small proof dependencies

This part of the project does not depend on the large tables of the paper.
-/

noncomputable section
namespace WeightedHilbert

/-- The one-profile upper bound of Section 5. -/
theorem upper_319 : Works 3.19 := OneProfile.works319 warmup

/-- Arbitrary finite sets, all complex coefficients, nearest spacings. -/
theorem bounds_small :
    (∀ c : ℝ, Works c → (315811334913780376569 : ℝ) / 10^20 < c) ∧
      Works 3.19 :=
  ⟨fun _ hc => decimal_lower_bound hc, upper_319⟩

/-- The two model curves give the exact lower endpoint used in this file. -/
theorem bounds_exact :
    (∀ c : ℝ, Works c → answer ≤ c) ∧ Works 3.19 :=
  ⟨fun _ hc => lower_bound hc, upper_319⟩

end WeightedHilbert
