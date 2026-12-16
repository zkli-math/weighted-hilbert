import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import WeightedHilbert.BearingTests

/-!
# Differentiating the mixed price at fixed cutoffs

Freezing the set of visits leaves a Cauchy integral. Its derivative is
a scalar price, provided the support stays away from the observers.
-/
noncomputable section
open Set MeasureTheory Filter
namespace WeightedHilbert.Bearing.Mixed
variable {p q d s : ℝ} {f : ℝ → ℝ}

def supported (d s : ℝ) (f : ℝ → ℝ) := ∀ z, f z ≠ 0 → d/2 ≤ |z-s|

def cauchy (f : ℝ → ℝ) (s : ℝ) := ∫ z, f z/(z-s)

lemma cauchy_int (hd : 0 < d) (hf : Integrable f) (hs : supported d s f) :
    Integrable (fun z => f z/(z-s)) := by
  refine Integrable.mono' (hf.norm.div_const (d/2))
    ((hf.aemeasurable.div (by fun_prop : Measurable (fun z : ℝ => z-s)).aemeasurable).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
  by_cases hz : f z = 0
  · simp [hz]
  rw [norm_div,Real.norm_eq_abs (z-s)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hd) (hs z hz)

lemma cauchy_deriv (hd : 0 < d) (hf : Integrable f) (hs : supported d s f) :
    Paid s f ∧ HasDerivAt (cauchy f) (price s f) s := by
  have hnear (t : ℝ) (ht : t ∈ Metric.ball s (d/4)) (z : ℝ) (hz : f z ≠ 0) :
      d/4 ≤ |z-t| := by
    rw [Metric.mem_ball,Real.dist_eq] at ht
    linarith [hs z hz,abs_sub_le z t s]
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (x₀ := s) (μ := volume) (F := fun t z => f z / (z-t))
    (F' := fun t z => f z / (z-t)^2) (bound := fun z => ‖f z‖/(d/4)^2)
    (by positivity : 0 < d/4)
    (Eventually.of_forall fun t =>
      (hf.aemeasurable.div (by fun_prop : Measurable (fun z : ℝ => z-t)).aemeasurable).aestronglyMeasurable)
    (cauchy_int hd hf hs)
    ((hf.aemeasurable.div (by fun_prop : Measurable (fun z : ℝ => (z-s)^2)).aemeasurable).aestronglyMeasurable)
    (Eventually.of_forall fun z t ht => by
      by_cases hz : f z = 0
      · simp [hz]
      rw [norm_div,norm_pow,Real.norm_eq_abs (z-t)]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (pow_le_pow_left₀ (by positivity) (hnear t ht z hz) 2))
    (hf.norm.div_const _)
    (Eventually.of_forall fun z t ht => by
      by_cases hz : f z = 0
      · simpa [hz] using hasDerivAt_const t (0:ℝ)
      have hne : z-t ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) (hnear t ht z hz))
      simpa using (hasDerivAt_const t (f z)).fun_div ((hasDerivAt_id' t).const_sub z) hne)

lemma diff_integral (hd : 0 < d) (hf : Integrable f)
    (hp : supported d p f) (hq : supported d q f) :
    Integrable (fun z => kernel p q z * f z) ∧
      (∫ z, kernel p q z * f z) = cauchy f q - cauchy f p := by
  have h : (fun z => kernel p q z * f z) = fun z => f z / (z-q) - f z / (z-p) := by
    funext z
    unfold kernel
    ring
  rw [h]
  exact ⟨(cauchy_int hd hf hq).sub (cauchy_int hd hf hp),
    integral_sub (cauchy_int hd hf hq) (cauchy_int hd hf hp)⟩

lemma compare {G G' : ℝ → ℝ} {E : ℝ} (hpq : p < q) (hd : 0 < d) (hf : Integrable f)
    (hs : ∀ s ∈ Icc p q, supported d s f)
    (hg : ∀ s ∈ Icc p q, HasDerivAt G (G' s) s)
    (hb : ∀ s ∈ Icc p q, |price s f - G' s| ≤ E) :
    Integrable (fun z => kernel p q z * f z) ∧
    |(∫ z, kernel p q z * f z) - (G q-G p)| ≤ (q-p)*E := by
  obtain ⟨hi,he⟩ := diff_integral hd hf (hs p (left_mem_Icc.mpr hpq.le))
    (hs q (right_mem_Icc.mpr hpq.le))
  refine ⟨hi,?_⟩
  let H := fun s => cauchy f s - G s
  let D := fun s => price s f - G' s
  have hh (s : ℝ) (hs' : s ∈ Icc p q) : HasDerivAt H (D s) s :=
    (cauchy_deriv hd hf (hs s hs')).2.fun_sub (hg s hs')
  have hc : ContinuousOn H (Icc p q) :=
    fun s hs' => (hh s hs').continuousAt.continuousWithinAt
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope H D hpq hc
    (fun s hs' => hh s (Ioo_subset_Icc_self hs'))
  rw [he,show cauchy f q - cauchy f p - (G q-G p) = H q - H p by unfold H;ring,
    ← (eq_div_iff (sub_pos.mpr hpq).ne').mp ht',abs_mul,abs_of_pos (sub_pos.mpr hpq),mul_comm]
  exact mul_le_mul_of_nonneg_left (hb t (Ioo_subset_Icc_self ht)) (sub_pos.mpr hpq).le

end WeightedHilbert.Bearing.Mixed
