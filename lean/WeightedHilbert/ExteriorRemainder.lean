import WeightedHilbert.ExteriorKernels
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The logarithmic remainder after cancellation

We need a uniform quadratic estimate on the whole nonnegative half-line.
It does not require any smallness condition on the individual densities.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace WeightedHilbert.Exterior

def loss (s h : ℝ) : ℝ := (h-s)/(1+s) - Real.log ((1+h)/(1+s))

private def gap (s h : ℝ) := (h-s)^2 / 2 - loss s h

private def slopeGap (s h : ℝ) := (h-s) * (1-1/((1+s)*(1+h)))

private lemma gap_der {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    HasDerivAt (gap s) (slopeGap s h) h := by
  have hd := (hasDerivAt_id' h).sub_const s
  have ht := ((hd.pow 2).div_const 2).sub ((hd.div_const (1+s)).sub
    ((((hasDerivAt_id' h).const_add 1).div_const (1+s)).log
      (show (1+h)/(1+s) ≠ 0 by positivity)))
  convert ht using 1
  norm_num [slopeGap, Pi.div_apply]
  field_simp
  ring

private lemma grad_sign {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) : 0 ≤ 1 - 1/((1+s)*(1+h)) :=
  sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith))

lemma loss_bounds {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    0 ≤ loss s h ∧ loss s h ≤ (h-s)^2 / 2 := by
  constructor
  · apply sub_nonneg.mpr
    refine le_trans (Real.log_le_sub_one_of_pos (by positivity : 0 < (1+h)/(1+s))) ?_
    apply le_of_eq
    field_simp
    ring
  have h₀ : gap s s = 0 := by simp [gap, loss, ne_of_gt (show 0 < 1+s by positivity)]
  suffices gap s s ≤ gap s h by
    rw [h₀, gap, sub_nonneg] at this
    exact this
  rcases le_total h s with hle|hle
  · have hmono : AntitoneOn (gap s) (Icc h s) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc h s)
        (fun t ht => (gap_der hs (hh.trans ht.1)).continuousAt.continuousWithinAt)
        (f' := slopeGap s) (fun t ht =>
          (gap_der hs (hh.trans (interior_subset ht).1)).hasDerivWithinAt)
      intro t ht
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (interior_subset ht).2)
        (grad_sign hs (hh.trans (interior_subset ht).1))
    exact hmono (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
  · have hmono : MonotoneOn (gap s) (Icc s h) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s h)
        (fun t ht => (gap_der hs (hs.trans ht.1)).continuousAt.continuousWithinAt)
        (f' := slopeGap s) (fun t ht =>
          (gap_der hs (hs.trans (interior_subset ht).1)).hasDerivWithinAt)
      intro t ht
      exact mul_nonneg (sub_nonneg.mpr (interior_subset ht).1)
        (grad_sign hs (hs.trans (interior_subset ht).1))
    exact hmono (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle

variable {ι : Type} [Fintype ι]

private lemma weighted {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (f : ι → ℝ) :
    ((∑ i, b i * f i) - ∑ i, b i)^2 ≤ (∑ i, b i) * ∑ i, b i * (f i - 1)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (b i)) (fun i => Real.sqrt (b i) * (f i - 1))
  have he (i : ι) : Real.sqrt (b i) * (Real.sqrt (b i) * (f i - 1)) =
      b i * f i - b i := by
    rw [← mul_assoc, Real.mul_self_sqrt (hb i), mul_sub, mul_one]
  simpa only [he, Finset.sum_sub_distrib, mul_pow, fun i => Real.sq_sqrt (hb i)] using h

/-- The two remaining densities after rescaling by positive reciprocal distances. -/
def rem (b p : ι → ℝ) (f : ℝ → ℝ) (r : ℝ) := ∑ i, b i * f (p i * r)

def error (b p : ι → ℝ) (r : ℝ) :=
  (loss (∑ i, b i) (rem b p left r) + loss (∑ i, b i) (rem b p right r)) / r^2

def majorant (b p : ι → ℝ) (r : ℝ) :=
  (∑ i, b i) / 2 * ∑ i, b i * p i^2 * square (p i*r)

theorem error_bounds {b p : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (hp : ∀ i, 0 < p i)
    {r : ℝ} (hr : 0 < r) :
    0 ≤ error b p r ∧ error b p r ≤ majorant b p r := by
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hb i)
  have hl := loss_bounds hs (show 0 ≤ rem b p left r from Finset.sum_nonneg
    (fun i _ => mul_nonneg (hb i) (by unfold left; positivity)))
  have ht := loss_bounds hs (show 0 ≤ rem b p right r from Finset.sum_nonneg
    (fun i _ => mul_nonneg (hb i) (by unfold right; split <;> positivity)))
  refine ⟨div_nonneg (add_nonneg hl.1 ht.1) (sq_nonneg _), ?_⟩
  have wl := weighted hb (fun i => left (p i*r))
  have wt := weighted hb (fun i => right (p i*r))
  unfold error
  refine le_trans (div_le_div_of_nonneg_right (add_le_add
    (hl.2.trans (div_le_div_of_nonneg_right wl (by norm_num)))
    (ht.2.trans (div_le_div_of_nonneg_right wt (by norm_num)))) (sq_nonneg _)) ?_
  have he (i : ι) : b i * p i^2 * square (p i*r) =
      (b i*(left (p i*r)-1)^2 + b i*(right (p i*r)-1)^2) / r^2 := by
    have h := hp i
    unfold square
    field_simp
  simp only [majorant, he, ← Finset.sum_div, Finset.sum_add_distrib]
  exact le_of_eq (by ring)

def linearPart (b p : ι → ℝ) (r : ℝ) :=
  (∑ i, b i * p i^2 * linear (p i*r)) / (1 + ∑ i, b i)

lemma linearPart_zero (b : ι → ℝ) {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    IntegrableOn (linearPart b p) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), linearPart b p r) = 0 := by
  have he : linear = RegularEntrance.pair := by
    funext r
    unfold linear left right RegularEntrance.pair RegularEntrance.plus RegularEntrance.minus
    ring
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      IntegrableOn (fun r => b i * p i^2 * linear (p i*r)) (Ioi 0) := by
    rw [he]
    exact (RegularEntrance.cancellation (b i) (hp i)).1
  unfold linearPart
  refine ⟨(integrable_finset_sum _ hi).div_const _, ?_⟩
  rw [integral_div, integral_finset_sum _ hi, he,
    Finset.sum_eq_zero (fun i _ => (RegularEntrance.cancellation (b i) (hp i)).2), zero_div]

lemma majorant_integral (b : ι → ℝ) {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    IntegrableOn (majorant b p) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), majorant b p r) =
        16/3 * (∑ i, b i) * ∑ i, b i * p i := by
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      IntegrableOn (fun r => b i * p i^2 * square (p i*r)) (Ioi 0) :=
    ((integrableOn_Ioi_comp_mul_left_iff square 0 (hp i)).mpr
      (by rw [mul_zero]; exact square_integral.1)).const_mul _
  have he (i : ι) : (∫ r in Ioi (0 : ℝ), b i * p i^2 * square (p i*r)) =
      32/3 * (b i * p i) := by
    rw [integral_const_mul, integral_comp_mul_left_Ioi square 0 (hp i),
      mul_zero, square_integral.2, smul_eq_mul]
    have hi' := hp i
    field_simp
  unfold majorant
  refine ⟨(integrable_finset_sum _ hi).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finset_sum _ hi]
  simp_rw [he, ← Finset.mul_sum]
  ring

lemma error_integral {b p : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (hp : ∀ i, 0 < p i) :
    IntegrableOn (error b p) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), error b p r) ∈
      Icc 0 (16/3 * (∑ i, b i) * ∑ i, b i * p i) := by
  obtain ⟨hi, he⟩ := majorant_integral b hp
  have hm : Measurable (error b p) := by
    have hl : Measurable left := by unfold left; fun_prop
    have hr : Measurable right := by
      unfold right
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
        (by fun_prop) measurable_const
    have hf (f : ℝ → ℝ) (h : Measurable f) : Measurable (rem b p f) := by
      unfold rem
      fun_prop
    have h₁ := hf _ hl
    have h₂ := hf _ hr
    unfold error loss
    fun_prop
  have hk : IntegrableOn (error b p) (Ioi 0) := by
    apply hi.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    obtain ⟨ha,hc⟩ := error_bounds hb hp (mem_Ioi.mp hr)
    rwa [Real.norm_eq_abs, abs_of_nonneg ha]
  refine ⟨hk, setIntegral_nonneg measurableSet_Ioi (fun r hr =>
    (error_bounds hb hp (mem_Ioi.mp hr)).1), ?_⟩
  rw [← he]
  exact setIntegral_mono_on hk hi measurableSet_Ioi (fun r hr =>
    (error_bounds hb hp (mem_Ioi.mp hr)).2)

theorem pair_identity (b : ι → ℝ) {p : ι → ℝ} (hp : ∀ i, 0 < p i) {r : ℝ} (hr : 0 < r) :
    (Real.log ((1 + rem b p right r)/(1 + ∑ i, b i)) +
      Real.log ((1 + rem b p left r)/(1 + ∑ i, b i))) / r^2 =
        linearPart b p r - error b p r := by
  have he (i : ι) : b i * p i^2 * linear (p i*r) =
      ((b i*left (p i*r)-b i) + (b i*right (p i*r)-b i)) / r^2 := by
    have h := hp i
    unfold linear
    field_simp
  simp only [linearPart, error, loss, rem, he, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

end WeightedHilbert.Exterior

