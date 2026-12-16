import WeightedHilbert.BearingCover
import WeightedHilbert.Exterior

/-!
# A quantitative comparison of logarithms

For a price P and the true logarithm L = log (S/d) consider the smaller
of |L-P| and exp(L-P)-1-(L-P). Truncation by the first term gives
integrability directly. Comparing with the second lets us add over all
sites. The difference from the first term is controlled in mean square.
-/
noncomputable section
open MeasureTheory Real
namespace WeightedHilbert.Bearing

def remainder (x : ℝ) := min |x| (exp x - 1 - x)

lemma remainder_nonneg (x : ℝ) : 0 ≤ remainder x := by
  exact le_min (abs_nonneg _) (by linarith [add_one_le_exp x])

lemma remainder_bound (x : ℝ) : (|x| - remainder x)^2 ≤ 4 * remainder x := by
  have he : exp x = exp (x/2) ^ 2 := by rw [sq, ← exp_add]; ring_nf
  have h₁ := add_one_le_exp (x/2)
  have h₂ : (exp (x/2)-1)^2 ≤ exp x - 1 - x := by
    rw [he]
    linarith
  rw [remainder, min_def]
  split
  · rw [sub_self,zero_pow (by decide : 2 ≠ 0)]
    positivity
  · rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
      have hp : 0 ≤ x - (exp x - 1 - x) := by
        rename_i h'
        rw [abs_of_nonneg h] at h'
        linarith
      have hu : x - (exp x - 1 - x) ≤ 2*(exp (x/2)-1) := by
        linarith [add_one_le_exp x]
      nlinarith only [pow_le_pow_left₀ hp hu 2,h₂]
    · rw [abs_of_nonpos h]
      have hp : 0 ≤ -x - (exp x - 1 - x) := by
        linarith [exp_le_one_iff.mpr h]
      have hu : -x - (exp x - 1 - x) ≤ 2*(1-exp (x/2)) := by
        rw [he]
        nlinarith [sq_nonneg (exp (x/2)-1)]
      nlinarith only [pow_le_pow_left₀ hp hu 2,h₂]

def error (p m : ℝ) (f g : ℝ → ℝ) (z : ℝ) :=
  m / (z-p)^2 * remainder (f z - g z)

def cost (p m : ℝ) (f g : ℝ → ℝ) := ∫ z, error p m f g z

variable {p m : ℝ} {f g : ℝ → ℝ}

lemma error_nonneg (hm : 0 ≤ m) (f g : ℝ → ℝ) (p z : ℝ) :
    0 ≤ error p m f g z :=
  mul_nonneg (div_nonneg hm (sq_nonneg _)) (remainder_nonneg _)

lemma cost_nonneg (hm : 0 ≤ m) (f g : ℝ → ℝ) (p : ℝ) :
    0 ≤ cost p m f g :=
  integral_nonneg (error_nonneg hm f g p)

lemma paid_measurable (h : Paid p f) : AEStronglyMeasurable f volume := by
  have hc : Continuous (fun z : ℝ => (z-p)^2) := by fun_prop
  unfold Paid at h
  have hh := h.1
  refine (hh.mul hc.aestronglyMeasurable).congr ?_
  filter_upwards [Phase.ae_off (fun _ : Unit => p)] with z hz
  exact div_mul_cancel₀ (f z) (pow_ne_zero 2 (sub_ne_zero.mpr (hz ())))

lemma error_integrable (hm : 0 ≤ m) (hf : Paid p f) (hg : Paid p g) :
    Integrable (error p m f g) := by
  have hc : Continuous remainder := by unfold remainder; fun_prop
  have hq : Measurable (fun z : ℝ => m / (z-p)^2) := by fun_prop
  have he : AEStronglyMeasurable (error p m f g) volume :=
    hq.aestronglyMeasurable.mul
      (hc.comp_aestronglyMeasurable ((paid_measurable hf).sub (paid_measurable hg)))
  unfold Paid at hf hg
  refine (((hf.sub hg).abs).const_mul m).mono' he (Filter.Eventually.of_forall fun z => ?_)
  simp only [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (error_nonneg hm f g p z)]
  have h : remainder (f z-g z) ≤ |f z-g z| := min_le_left _ _
  rw [error,← sub_div,abs_div,abs_of_nonneg (sq_nonneg (z-p)),← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hm) (sq_nonneg _)

end WeightedHilbert.Bearing
