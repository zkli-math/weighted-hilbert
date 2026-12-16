import WeightedHilbert.RateTravelCount
import WeightedHilbert.InteriorBound

/-!
# The loss at crossings of marked strings

For each ordered, closed configuration the estimate includes all
marked targets and all observers at index difference at least 43.
Only the two original certificate checks are needed.
-/
noncomputable section
namespace WeightedHilbert.RateTravel
open Strings

variable {n m : ℕ} {f : Tab.Data.Files} {x b : Fin n → ℝ} {a : ℝ}

def constant (a : ℝ) := (43 * stretch^3) * (2 * Real.pi) / margin a

lemma constant_pos (ha : TestPoint a) : 0 < constant a := by
  have h := stretch_pos
  have h' := margin_pos ha
  unfold constant
  positivity

theorem travel_bound (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (ha : TestPoint a) (hn : 1 ≤ n) (hx : StrictMono x) (hb : Nearest x b)
    (hc : ClosedGaps n x b) (u : Fin n → ℂ) :
    travel x b u ≤ constant a * (envelope a * W b u - energy x (mass u) 0) := by
  have hm := margin_pos ha
  have reg := enhanced_of_checks ha hr ht
  have tab := (Tab.Data.sound ht ha).2.2.increase ha.le_envelope
  obtain ⟨r,l,p,q,tests,both⟩ := extra_tests hm.le (Boundary.M₂_nonneg ha) reg tab hn hx hb hc
  have he := energy_extra hx hb.toAdmissible tests both (mass_nonneg u)
    (entropy_integrable phaseIdentity phaseMaximum hx.injective (mass_nonneg u) le_rfl)
  have hs := stretch_pos
  apply (mul_le_mul_iff_right₀ hm).mp
  refine (travel_le hx hb.pos hm.le u).trans ?_
  refine (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 43 * stretch^3)).trans_eq ?_
  rw [constant,W]
  field_simp

/-- Section 11.1. The constant is independent of the configuration and
of the number of sites. The energy form allows compression first. -/
theorem crossloss (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {y b : Fin n → ℝ}, 1 ≤ n → StrictMono y →
      Nearest y b → ClosedGaps n y b → ∀ u : Fin n → ℂ,
      travel y b u ≤ C * (answer * W b u - energy y (mass u) 0) := by
  obtain ⟨a,h⟩ := crossing_exists
  refine ⟨constant a,constant_pos h.test,?_⟩
  intro n y b hn hy hb hc u
  rw [← h.at_min]
  exact travel_bound hr ht h.test hn hy hb hc u

end WeightedHilbert.RateTravel
