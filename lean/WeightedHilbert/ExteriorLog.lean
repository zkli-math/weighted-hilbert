import WeightedHilbert.LogIntegral
import WeightedHilbert.PhaseLaws

/-!
# A logarithmic derivative at an exterior point

The rational integral still has a convenient form if the first coefficient
is complex. We subtract an odd function to make the integral absolute.
This is an alternative to the expansion by individual moments in the
original regular entrance check.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace WeightedHilbert.Exterior
open LogIntegral

variable {ι : Type} [Fintype ι]

def adjusted (x : ι → ℝ) (u : ι → ℂ) (y : ℝ) : ℝ :=
  Real.log (Complex.normSq (cauchy x u 1 y)) + (∑ i, u i).im * slope y

/-- The imaginary part of the residue sum gives the correction. -/
theorem adjusted_log (x : ι → ℝ) (u : ι → ℂ)
    (hz : ∀ z : ℂ, 0 < z.im → cauchy x u 1 z ≠ 0) :
    Integrable (adjusted x u) ∧
    (∫ y, adjusted x u y) = 2 * Real.pi * (∑ i, u i).re := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    have h₀ : adjusted x u = fun _ => 0 := by funext y; simp [adjusted, cauchy]
    simp [h₀]
  | inr h =>
    obtain ⟨m, hc, hr, hn, he⟩ := factorization x u hz
    let w : m → ℂ := fun j => (j : ℂ)
    let p : ι → ℂ := fun i => (x i : ℂ)
    have hw : (∑ j, w j) = (∑ i, p i) - Complex.I * ∑ i, u i :=
      (Multiset.sum_eq_sum_coe m).symm.trans hr
    have hcard : Fintype.card m = Fintype.card ι := (Multiset.card_coe m).trans hc
    have hf : (fun y => sumCorrected w y - sumCorrected p y) =ᵐ[volume] adjusted x u := by
      filter_upwards [ae_off w, ae_off p] with y h₁ h₂
      have hp : cauchy x u 1 y * linearProd p y = linearProd w y := he _ h₂
      have hne : cauchy x u 1 y ≠ 0 := by
        intro hz'
        exact linearProd_ne h₁ (hp.symm.trans (by rw [hz', zero_mul]))
      rw [sumCorrected_value h₁, sumCorrected_value h₂, hcard, hw, ← hp, adjusted,
        Complex.normSq_mul, Real.log_mul (Complex.normSq_pos.mpr hne).ne'
          (Complex.normSq_pos.mpr (linearProd_ne h₂)).ne', Complex.sub_re, Complex.I_mul_re]
      ring
    have h₁ := sumCorrected_integral w (fun j => hn _ (Multiset.coe_mem (x := j)))
    have h₂ := sumCorrected_integral p (fun i => by simp [p])
    refine ⟨(h₁.1.sub h₂.1).congr hf, ?_⟩
    rw [← integral_congr_ae hf, integral_sub h₁.1 h₂.1, h₁.2, h₂.2, hcard, hw,
      Complex.sub_im, Complex.I_mul_im]
    ring

end WeightedHilbert.Exterior

