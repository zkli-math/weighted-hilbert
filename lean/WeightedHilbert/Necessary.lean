import WeightedHilbert.Insertion
import WeightedHilbert.Phase
import WeightedHilbert.Progression

/-!
# A necessary condition with one parameter for all scales

The results here are unconditional theorems. None of the arithmetic
comparisons for the particular lengths 42 and 43 is used.
-/
noncomputable section
open ComplexConjugate
namespace WeightedHilbert

/-- The unrotated complex sum, in the more usual number-theoretic notation. -/
def hilbertSum {ι : Type} [Fintype ι] (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, conj (u i) * u j / ((x i - x j : ℝ) : ℂ)

theorem norm_hilbertSum {ι : Type} [Fintype ι] (x : ι → ℝ) (u : ι → ℂ) :
    ‖hilbertSum x u‖ = |H x u| := by
  have he : cForm x u = Complex.I * hilbertSum x u := by
    simp only [cForm, hilbertSum, Finset.mul_sum, ← mul_div_assoc, ← mul_assoc]
  rw [← cForm_norm, he, norm_mul, Complex.norm_I, one_mul]

/-- Proposition 3.1, with all analytic inputs proved. -/
theorem insertion {c : ℝ} (hc : Works c) : ∃ a : ℝ, 0 < a ∧ Strong a c := by
  obtain ⟨a, ha, hu⟩ := insertion_unit phaseIdentity phaseMaximum (works_iff_aux.mp hc)
  exact ⟨a, hu.positive phaseIdentity phaseMaximum ha,
    hu.strong phaseIdentity phaseMaximum ha⟩

theorem Works.strict {c : ℝ} (hc : Works c)
    {ι : Type} [Fintype ι] {x b : ι → ℝ} (hb : Admissible x b)
    {u : ι → ℂ} (hu : u ≠ 0) :
    ‖hilbertSum x u‖ < c * W b u := by
  obtain ⟨a, ha, h⟩ := insertion hc
  rw [norm_hilbertSum]
  exact h.strict ha hb hu

/-- Every admissible global constant controls all the progression problems
at a single positive parameter, independent of the length. -/
theorem Works.progressions {c : ℝ} (hc : Works c) :
    ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, ModelBound n a c := by
  obtain ⟨a, ha, h⟩ := insertion hc
  exact ⟨a, ha, h.modelBound⟩

theorem Works.two {c : ℝ} (hc : Works c) :
    ∃ a : ℝ, 0 < a ∧ TwoBound a c := by
  obtain ⟨a, ha, h⟩ := insertion hc
  exact ⟨a, ha, h.twoBound⟩

end WeightedHilbert
