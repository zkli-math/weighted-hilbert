import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import WeightedHilbert.StoppingKernels

/-!
# Appendix B. Integrating a single step

The backward kernel includes its cutoff point so that all the disjoint
intervals can be taken open on the left. This changes no integral.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace WeightedHilbert.Warmup

def posWeight (y v : ℝ) : ℝ := 1 / (1 + y * v)^2

def negWeight (y : ℝ) : ℝ → ℝ :=
  (Iic (1 / (2 * y))).indicator (fun v => 1 / (1 - y * v)^2)

def kernel (y v : ℝ) : ℝ := posWeight y v + negWeight y v

lemma posWeight_bounds {y v : ℝ} (hy : 0 < y) (hv : 0 < v) :
    posWeight y v ∈ Icc (0 : ℝ) 1 := by
  unfold posWeight
  refine ⟨by positivity, ?_⟩
  exact div_le_self zero_le_one (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))

lemma negWeight_bounds {y v : ℝ} (hy : 0 < y) :
    negWeight y v ∈ Icc (0 : ℝ) 4 := by
  unfold negWeight
  by_cases h : v ∈ Iic (1 / (2 * y))
  · rw [indicator_of_mem h]
    have hv := (le_div_iff₀ (by positivity : 0 < 2 * y)).mp h
    have hd : 1 / 2 ≤ 1 - y * v := by linarith
    refine ⟨by positivity, ?_⟩
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 - y * v))).mpr
    nlinarith [sq_nonneg (1 - y*v - 1/2)]
  · rw [indicator_of_notMem h]
    exact ⟨le_rfl, by norm_num⟩

lemma kernel_bounds {y v : ℝ} (hy : 0 < y) (hv : 0 < v) : kernel y v ∈ Icc (0 : ℝ) 5 := by
  obtain ⟨ha, hb⟩ := posWeight_bounds hy hv
  obtain ⟨hc, hd⟩ := negWeight_bounds (v := v) hy
  exact ⟨add_nonneg ha hc, by unfold kernel; linarith⟩

lemma posWeight_meas (y : ℝ) : Measurable (posWeight y) := by
  unfold posWeight
  fun_prop

lemma negWeight_meas (y : ℝ) : Measurable (negWeight y) := by
  exact Measurable.indicator (by fun_prop) measurableSet_Iic

lemma kernel_meas (y : ℝ) : Measurable (kernel y) :=
  (posWeight_meas y).add (negWeight_meas y)

lemma weighted_int {s : Set ℝ} (hs : MeasurableSet s) {f g : ℝ → ℝ} {b : ℝ}
    (hf : IntegrableOn f s) (hg : Measurable g)
    (hb : ∀ v ∈ s, g v ∈ Icc (0 : ℝ) b) :
    IntegrableOn (fun v => f v * g v) s := by
  refine Integrable.mono' ((Integrable.norm hf).mul_const b)
    ((Integrable.aestronglyMeasurable hf).mul hg.aestronglyMeasurable) ?_
  refine ae_restrict_of_forall_mem hs fun v hv => ?_
  rw [norm_mul, Real.norm_of_nonneg (hb v hv).1]
  exact mul_le_mul_of_nonneg_left (hb v hv).2 (norm_nonneg _)

lemma kernel_int {s : Set ℝ} (hs : MeasurableSet s) (hs' : s ⊆ Ioi 0)
    {f : ℝ → ℝ} (hf : IntegrableOn f s) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun v => f v * kernel y v) s :=
  weighted_int hs hf (kernel_meas y) (fun _ hv => kernel_bounds hy (hs' hv))

lemma kernel_eq {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) {y : ℝ} (hy : 0 < y) :
    (∫ v in Ioi (0 : ℝ), f v * kernel y v) =
      (∫ v in Ioi (0 : ℝ), f v / (1+y*v)^2) +
      ∫ v in Ioo (0 : ℝ) (1/(2*y)), f v / (1-y*v)^2 := by
  have hp := weighted_int measurableSet_Ioi hf (posWeight_meas y)
    (fun _ hv => posWeight_bounds hy hv)
  have hn := weighted_int measurableSet_Ioi hf (negWeight_meas y)
    (fun _ _ => negWeight_bounds hy)
  have he (v : ℝ) : f v * negWeight y v =
      (Iic (1 / (2 * y))).indicator (fun t => f t / (1-y*t)^2) v := by
    by_cases h : v ∈ Iic (1 / (2*y))
    · rw [negWeight, indicator_of_mem h, indicator_of_mem h, mul_one_div]
    · rw [negWeight, indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  simp only [kernel, mul_add]
  rw [integral_add hp hn]
  simp only [he, posWeight, mul_one_div, setIntegral_indicator measurableSet_Iic,
    Ioi_inter_Iic, integral_Ioc_eq_integral_Ioo]

def whole (l r y : ℝ) : ℝ := (r-l) / ((1+y*l)*(1+y*r))

def partialStep (l y : ℝ) : ℝ := 1 / y - l / (1 - y*l)

def backwardStep (l r y : ℝ) : ℝ :=
  if 2*y*r ≤ 1 then whole l r (-y)
  else if 2*y*l ≤ 1 then partialStep l y else 0

def step (l r y : ℝ) : ℝ := whole l r y + backwardStep l r y

lemma integrate_weight {l r a : ℝ} (hlr : l ≤ r) (h : ∀ t ∈ Icc l r, 0 < 1 + a*t) :
    (∫ v in Ioc l r, 1 / (1 + a*v)^2) = whole l r a := by
  have hd (t : ℝ) (ht : t ∈ uIcc l r) :
      HasDerivAt (fun v => v / (1+a*v)) (1 / (1+a*t)^2) t := by
    rw [uIcc_of_le hlr] at ht
    convert (hasDerivAt_id' t).div
      (((hasDerivAt_id' t).const_mul a).const_add 1) (h t ht).ne' using 1
    ring
  have hc : ContinuousOn (fun v => 1 / (1 + a*v)^2) (Icc l r) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) (fun t ht => pow_ne_zero _ (h _ ht).ne')
  rw [← intervalIntegral.integral_of_le hlr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hlr),
    whole]
  have ht := h l (left_mem_Icc.mpr hlr)
  have hu := h r (right_mem_Icc.mpr hlr)
  rw [div_sub_div _ _ hu.ne' ht.ne']
  congr 1 <;> ring

lemma integrate_backward_whole {l r y : ℝ} (hlr : l ≤ r) (hy : 0 < y)
    (hr : 2*y*r ≤ 1) :
    (∫ v in Ioc l r, 1 / (1 - y*v)^2) = whole l r (-y) := by
  have h (v : ℝ) (hv : v ∈ Icc l r) : 0 < 1 + -y*v := by
    nlinarith [mul_le_mul_of_nonneg_left hv.2 hy.le]
  simpa only [neg_mul, ← sub_eq_add_neg] using integrate_weight hlr h

lemma whole_at_cut {l y : ℝ} (hy : 0 < y) (hl : 2*y*l ≤ 1) :
    whole l (1 / (2*y)) (-y) = partialStep l y := by
  have hp : 0 < 1 - y*l := by linarith
  have hh : 1 + -y * (1 / (2*y)) = 1 / 2 := by field_simp; ring
  unfold whole partialStep
  rw [hh, neg_mul, ← sub_eq_add_neg]
  field_simp
  ring

lemma integrate_negative {l r y : ℝ} (hlr : l ≤ r) (hy : 0 < y) :
    (∫ v in Ioc l r, negWeight y v) = backwardStep l r y := by
  have hm (t : ℝ) : 2*y*t ≤ 1 ↔ t ≤ 1 / (2*y) := by
    rw [le_div_iff₀ (by positivity : 0 < 2*y), mul_comm t]
  unfold negWeight backwardStep
  rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic]
  split_ifs with hr hl
  · rw [inf_eq_left.mpr ((hm r).mp hr), integrate_backward_whole hlr hy hr]
  · rw [inf_eq_right.mpr (le_of_not_ge (mt (hm r).mpr hr)),
      integrate_backward_whole ((hm l).mp hl) hy (by field_simp; exact le_rfl),
      whole_at_cut hy hl]
  · have hcut := le_of_not_ge (mt (hm l).mpr hl)
    rw [Ioc_eq_empty_iff.mpr (not_lt.mpr ((inf_le_right : r ⊓ _ ≤ _).trans hcut))]
    simp

lemma integrate_step {l r y : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hy : 0 < y) :
    (∫ v in Ioc l r, kernel y v) = step l r y := by
  have one : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc l r) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hp : IntegrableOn (posWeight y) (Ioc l r) := by
    simpa only [one_mul] using weighted_int measurableSet_Ioc one (posWeight_meas y)
      (fun _ hv => posWeight_bounds hy (hl.trans hv.1))
  have hn : IntegrableOn (negWeight y) (Ioc l r) := by
    simpa only [one_mul] using weighted_int measurableSet_Ioc one (negWeight_meas y)
      (fun _ _ => negWeight_bounds hy)
  have h (v : ℝ) (hv : v ∈ Icc l r) : 0 < 1 + y*v := by
    have hpos : 0 < v := hl.trans_le hv.1
    positivity
  unfold kernel step
  rw [integral_add hp hn, integrate_negative hlr hy]
  exact congrArg (fun z => z + backwardStep l r y) (integrate_weight hlr h)

lemma step_nonneg {l r y : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hy : 0 < y) :
    0 ≤ step l r y := by
  rw [← integrate_step hl hlr hy]
  exact setIntegral_nonneg measurableSet_Ioc fun _ hv => (kernel_bounds hy (hl.trans hv.1)).1

end WeightedHilbert.Warmup
