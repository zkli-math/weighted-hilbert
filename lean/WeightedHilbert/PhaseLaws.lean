import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import WeightedHilbert.PhaseTransform
/-!
# The individual logarithmic integrals

Section 2. Both formulas follow from the same normalized rational integral.
The change of variable uses the full punctured real line. Hence the two
components of the domain enter only once, with no multiplicity factor.
-/
noncomputable section
open MeasureTheory ComplexConjugate Filter Topology
open scoped BigOperators
namespace WeightedHilbert.Phase
variable {ι : Type} [Fintype ι]

lemma ae_off (x : ι → ℝ) : ∀ᵐ y : ℝ, ∀ i, y ≠ x i := by
  apply ae_all_iff.mpr
  intro i
  rw [ae_iff]
  simp

private lemma restrict_except (a : ℝ) :
    (volume : Measure ℝ).restrict ({a}ᶜ) = volume := by
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  simp

/-- Lebesgue substitution for (w=1/(a-y)). -/
theorem mobius_integral (a : ℝ) {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable (fun y => g (mobius a y) / (y - a)^2) ∧
    (∫ y : ℝ, g (mobius a y) / (y - a)^2) = ∫ w : ℝ, g w := by
  have hi : Set.InjOn (mobius a) ({a}ᶜ) :=
    (inv_injective.comp sub_right_injective).injOn
  have him : mobius a '' {a}ᶜ = {0}ᶜ := by
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ≠ a := hy
      exact inv_ne_zero (sub_ne_zero.mpr (Ne.symm hy'))
    · intro _
      refine ⟨a - w⁻¹, ?_, ?_⟩
      · simp_all
      · simp [mobius]
  have hd : ∀ y ∈ ({a}ᶜ : Set ℝ),
      HasDerivWithinAt (mobius a) (1 / (y - a)^2) ({a}ᶜ) y := by
    intro y hy
    have hy' : y ≠ a := hy
    have h := ((hasDerivAt_id' y).const_sub a).inv (sub_ne_zero.mpr (Ne.symm hy'))
    rw [neg_neg, sub_sq_comm a y] at h
    exact h.hasDerivWithinAt
  have hs := (measurableSet_singleton a).compl
  have hint := (integrableOn_image_iff_integrableOn_abs_deriv_smul hs hd hi g).mp
    hg.integrableOn
  have heq := integral_image_eq_integral_abs_deriv_smul hs hd hi g
  have hpt (y : ℝ) : |1 / (y - a)^2| • g (mobius a y) = g (mobius a y) / (y - a)^2 := by
    rw [smul_eq_mul, abs_of_nonneg (by positivity), one_div, mul_comm, div_eq_mul_inv]
  simp only [IntegrableOn, hpt, him, restrict_except] at hint heq
  exact ⟨hint, heq.symm⟩

/-- The entropy integral contributed by each nonzero site. -/
theorem siteLaw (hlog : NormalizedLog) : SiteLaw := by
  intro I inst x hx u r _ hm i hi
  obtain ⟨hint, hval⟩ := normalized_at_site hlog hx hm hi
  obtain ⟨hsub, hsub'⟩ := mobius_integral (x i) hint
  have he : (fun y : ℝ => Real.log (Complex.normSq
      (cauchy (shifted x i) (newCoeff x u r i) 1 (mobius (x i) y))) / (y - x i)^2)
        =ᵐ[volume] siteLog x u r i := by
    filter_upwards [ae_off x] with y hy
    simp only [siteLog, transformed_boundary hx hm hi hy]
  exact ⟨hsub.congr he, (integral_congr_ae he.symm).trans (hsub'.trans hval)⟩

private lemma background_cauchy (x : ι → ℝ) (u : ι → ℂ) {r : ℝ} (hr : r ≠ 0)
    (z : ℂ) :
    cauchy x (fun i => u i / (r : ℂ)) 1 z = cauchy x u r z / (r : ℂ) := by
  unfold cauchy
  rw [add_div, div_self (Complex.ofReal_ne_zero.mpr hr), Complex.ofReal_one,
    mul_div_assoc, Finset.sum_div]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The logarithm of the background term at positive background. -/
theorem backgroundLaw (hlog : NormalizedLog) : BackgroundLaw := by
  intro I inst x hx u r hr hm
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsum : (∑ i, u i / (r : ℂ)).im = 0 := by
    rw [← Finset.sum_div, Complex.div_ofReal_im, sum_real hm hr.ne', zero_div]
  have hz (z : ℂ) (hz' : 0 < z.im) :
      cauchy x (fun i => u i / (r : ℂ)) 1 z ≠ 0 := by
    rw [background_cauchy x u hr.ne']
    exact div_ne_zero (upper_ne_zero hx hm (.inl hr.ne') hz') hr'
  obtain ⟨hint, hval⟩ := hlog x _ hx hsum hz
  have he : (fun y : ℝ => Real.log (Complex.normSq
      (cauchy x (fun i => u i / (r : ℂ)) 1 y))) =ᵐ[volume]
      (fun y => Real.log (1 + density x (mass u) y / r ^ 2)) := by
    filter_upwards [ae_off x] with y hy
    rw [background_cauchy x u hr.ne', Complex.normSq_div, boundary hx hm hy,
      Complex.normSq_ofReal, ← sq, add_div, div_self (pow_ne_zero 2 hr.ne')]
  refine ⟨hint.congr he, (integral_congr_ae he.symm).trans (hval.trans ?_)⟩
  rw [← Finset.sum_div, Complex.div_ofReal_re, mul_div_assoc]

end WeightedHilbert.Phase
