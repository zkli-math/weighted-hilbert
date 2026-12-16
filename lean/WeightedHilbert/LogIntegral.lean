import WeightedHilbert.LogIntegralHorizontal
import WeightedHilbert.LogIntegralPolynomial

/-!
# The normalized rational logarithm in Section 2

Clear the real poles, count the complex zeros with multiplicities, and
apply the single-factor logarithm formula. Both reference terms cancel.
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Classical
namespace WeightedHilbert
namespace LogIntegral

variable {ι : Type} [Fintype ι]

/-- All sites enter the denominator, even if the numerator cancels a factor. -/
def linearProd (w : ι → ℂ) (y : ℝ) : ℂ := ∏ i, ((y : ℂ) - w i)

def sumCorrected (w : ι → ℂ) (y : ℝ) : ℝ := ∑ i, corrected (w i) y

lemma ae_off (w : ι → ℂ) : ∀ᵐ y : ℝ, ∀ i, (y : ℂ) ≠ w i := by
  rw [ae_all_iff]
  intro i
  filter_upwards [show ∀ᵐ y : ℝ, y ≠ (w i).re by
      simp [ae_iff, measure_singleton]] with y hy
  exact fun h => hy (congrArg Complex.re h)

lemma linearProd_ne {w : ι → ℂ} {y : ℝ} (h : ∀ i, (y : ℂ) ≠ w i) :
    linearProd w y ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (h i))

lemma sumCorrected_value {w : ι → ℂ} {y : ℝ} (h : ∀ i, (y : ℂ) ≠ w i) :
    sumCorrected w y =
      log (Complex.normSq (linearProd w y)) - (Fintype.card ι : ℝ) * line y +
        (∑ i, w i).re * slope y := by
  have hne (i : ι) (_ : i ∈ Finset.univ) : Complex.normSq ((y : ℂ) - w i) ≠ 0 :=
    (Complex.normSq_pos.mpr (sub_ne_zero.mpr (h i))).ne'
  rw [linearProd, map_prod, log_prod _ _ hne, Complex.re_sum, Finset.sum_mul]
  simp only [sumCorrected, corrected, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma sumCorrected_integral (w : ι → ℂ) (hn : ∀ i, (w i).im ≤ 0) :
    Integrable (sumCorrected w) ∧
      (∫ y, sumCorrected w y) = 2 * π * (-(∑ i, w i).im - (Fintype.card ι : ℝ)) := by
  have h (i : ι) (_ : i ∈ Finset.univ) : Integrable (corrected (w i)) :=
    (corrected_integral (w i)).1
  refine ⟨integrable_finset_sum _ h, ?_⟩
  unfold sumCorrected
  rw [integral_finset_sum _ h]
  simp only [fun i => (corrected_integral (w i)).2, fun i => abs_of_nonpos (hn i),
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Complex.im_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

lemma corrected_difference {κ : Type} [Fintype κ] (w : κ → ℂ) (p : ι → ℂ)
    (g : ℝ → ℂ) (hc : Fintype.card κ = Fintype.card ι)
    (hr : (∑ j, w j).re = (∑ i, p i).re)
    (he : ∀ y : ℝ, (∀ i, (y : ℂ) ≠ p i) → g y * linearProd p y = linearProd w y) :
    (fun y => sumCorrected w y - sumCorrected p y) =ᵐ[volume]
      (fun y => log (Complex.normSq (g y))) := by
  filter_upwards [ae_off w, ae_off p] with y hw hp
  have hne : g y ≠ 0 := by
    intro hz
    apply linearProd_ne hw
    rw [← he y hp, hz, zero_mul]
  rw [sumCorrected_value hw, sumCorrected_value hp, hc, hr, ← he y hp,
    Complex.normSq_mul, log_mul (Complex.normSq_pos.mpr hne).ne'
      (Complex.normSq_pos.mpr (linearProd_ne hp)).ne']
  ring

end LogIntegral

open LogIntegral

/-- Section 2, the normalized rational logarithm formula with all its integrability hypotheses. -/
theorem normalizedLog : NormalizedLog := by
  intro ι inst x u _hu hs hz
  cases isEmpty_or_nonempty ι with
  | inl h =>
    simp [cauchy]
  | inr h =>
    obtain ⟨m, hc, hr, hn, he⟩ := factorization x u hz
    let w : m → ℂ := fun j => (j : ℂ)
    let p : ι → ℂ := fun i => (x i : ℂ)
    have hw : (∑ j, w j) = (∑ i, p i) - Complex.I * ∑ i, u i :=
      (Multiset.sum_eq_sum_coe m).symm.trans hr
    have hre : (∑ j, w j).re = (∑ i, p i).re := by
      rw [hw, Complex.sub_re, Complex.I_mul_re, hs, neg_zero, sub_zero]
    have hcard : Fintype.card m = Fintype.card ι := (Multiset.card_coe m).trans hc
    have hf := corrected_difference w p (fun y => cauchy x u 1 y) hcard hre
      (fun y hy => he y hy)
    have h₁ := sumCorrected_integral w (fun j => hn _ (Multiset.coe_mem (x := j)))
    have h₂ := sumCorrected_integral p (fun i => by simp [p])
    refine ⟨(h₁.1.sub h₂.1).congr hf, ?_⟩
    rw [← integral_congr_ae hf, integral_sub h₁.1 h₂.1, h₁.2, h₂.2, hcard, hw,
      Complex.sub_im, Complex.I_mul_im]
    ring

end WeightedHilbert
