import WeightedHilbert.RegularDerivKernels

/-!
# The moving cutoff in the backward kernel

Subtract the value at the moving boundary before differentiating. The
remainder has a uniform Lipschitz bound, and the subtracted term uses
only the ordinary fundamental theorem of calculus.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators
namespace WeightedHilbert.RegularGrid

open Stopping Regular

def edge (y : ℝ) : ℝ := 1 / (2*y)

lemma edge_pos {y : ℝ} (hy : 0 < y) : 0 < edge y := by unfold edge; positivity

lemma edge_lt {v y : ℝ} (hy : 0 < y) : v < edge y ↔ y*v < 1/2 := by
  rw [edge, lt_div_iff₀ (by positivity : 0 < 2*y)]
  constructor <;> intro h <;> linarith

lemma edge_le {v y : ℝ} (hy : 0 < y) : v ≤ edge y ↔ y*v ≤ 1/2 := by
  rw [edge, le_div_iff₀ (by positivity : 0 < 2*y)]
  constructor <;> intro h <;> linarith

lemma edge_iff {v y : ℝ} (hv : 0 < v) (hy : 0 < y) : v < edge y ↔ y < edge v := by
  rw [edge_lt hy, edge_lt hv, mul_comm]

lemma edge_mul {y : ℝ} (hy : 0 < y) : edge y * y = 1/2 := by
  unfold edge
  field_simp

private def raw (c v t : ℝ) : ℝ := c * (t * fKer (t * (-v)) - 4 * t)

private def clip (K : ℝ → ℝ) (y v : ℝ) : ℝ := raw (K v) v (min y (edge v))

private def clipSlope (K : ℝ → ℝ) (y : ℝ) : ℝ → ℝ :=
  (Ioo 0 (edge y)).indicator (fun v => K v * (gKer (y * (-v)) - 4))

private lemma raw_D (c : ℝ) {v t : ℝ} (hv : 0 < v) (ht : t ≤ edge v) :
    HasDerivAt (raw c v) (c * (gKer (t * (-v)) - 4)) t := by
  have h : 1 + t * (-v) ≠ 0 := by linarith [(edge_le hv).mp ht]
  have hd := ((scaled_deriv (-v) h).sub ((hasDerivAt_id' t).const_mul 4)).const_mul c
  rw [mul_one] at hd
  exact hd

private lemma raw_endpoint (c : ℝ) {v : ℝ} (hv : 0 < v) : raw c v (edge v) = 0 := by
  rw [raw, fKer, mul_neg, edge_mul hv]
  ring

private lemma raw_lip (c : ℝ) {v : ℝ} (hv : 0 < v) :
    LipschitzOnWith (Real.nnabs (16 * ‖c‖)) (raw c v) (Icc 0 (edge v)) := by
  apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (f' := fun t => c * (gKer (t * (-v)) - 4))
    (fun t ht => (raw_D c hv ht.2).hasDerivWithinAt)
  intro t ht
  have h₁ : -(1/2) ≤ t * (-v) := by linarith [(edge_le hv).mp ht.2]
  have h₂ : t * (-v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 (by linarith)
  have hg : |gKer (t * (-v)) - 4| ≤ 16 := by
    apply (abs_sub _ _).trans
    have hu := gKer_backward h₁ h₂
    rw [show |(4 : ℝ)| = 4 by norm_num]
    linarith
  rw [← NNReal.coe_le_coe, coe_nnnorm, norm_mul, Real.norm_eq_abs (gKer _ - _),
    Real.coe_nnabs, abs_of_nonneg (by positivity : 0 ≤ 16 * ‖c‖), mul_comm 16]
  exact mul_le_mul_of_nonneg_left hg (norm_nonneg _)

private lemma clip_lip (K : ℝ → ℝ) {v y : ℝ} (hv : 0 < v) :
    LipschitzOnWith (Real.nnabs (16 * ‖K v‖)) (fun t => clip K t v) (Metric.ball y y) := by
  have hh : LipschitzOnWith 1 (fun t => min t (edge v)) (Metric.ball y y) :=
    (LipschitzWith.id.min_const (edge v)).lipschitzOnWith
  have hs : MapsTo (fun t => min t (edge v)) (Metric.ball y y) (Icc 0 (edge v)) := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    exact ⟨le_min (by linarith [ht.1]) (edge_pos hv).le, min_le_right _ _⟩
  simpa only [mul_one] using (raw_lip (K v) hv).comp hh hs

private lemma clip_D (K : ℝ → ℝ) {v y : ℝ} (hv : 0 < v) (hy : 0 < y)
    (hne : v ≠ edge y) :
    HasDerivAt (fun t => clip K t v) (clipSlope K y v) y := by
  rcases lt_or_gt_of_ne hne with h|h
  · have h' := (edge_iff hv hy).mp h
    rw [clipSlope, indicator_of_mem (show v ∈ Ioo 0 (edge y) from ⟨hv,h⟩)]
    apply (raw_D (K v) hv h'.le).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds h'] with t ht
    rw [clip, min_eq_left ht.le]
  · have h' : edge v < y := by
      have hn := not_le.mpr h
      rw [edge_le hy, not_le] at hn
      apply lt_of_not_ge
      rw [edge_le hv, not_le, mul_comm]
      exact hn
    rw [clipSlope, indicator_of_notMem (show v ∉ Ioo 0 (edge y) from
      fun h₀ => not_lt_of_ge h.le h₀.2)]
    apply (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h'] with t ht
    rw [clip, min_eq_right ht.le, raw_endpoint _ hv]

private lemma clip_meas {K : ℝ → ℝ} (hK : Measurable K) (y : ℝ) : Measurable (clip K y) := by
  unfold clip raw edge
  fun_prop

private lemma clip_integral {K : ℝ → ℝ} (hi : IntegrableOn K (Ioi 0)) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (clip K y) (Ioi 0) ∧
    (∫ v in Ioi (0 : ℝ), clip K y v) =
      y * backward K y - (4*y) * ∫ v in Ioo (0 : ℝ) (edge y), K v := by
  let H := fun v => y * (K v / (1-y*v)^2) - (4*y) * K v
  have hg : IntegrableOn (fun v => y * (K v / (1-y*v)^2)) (Ioo 0 (edge y)) :=
    (backward_int hi hy).const_mul y
  have hh : IntegrableOn (fun v => (4*y) * K v) (Ioo 0 (edge y)) :=
    (hi.mono_set Ioo_subset_Ioi_self).const_mul _
  have hH : IntegrableOn H (Ioo 0 (edge y)) := hg.sub hh
  have he : clip K y =ᵐ[volume.restrict (Ioi (0 : ℝ))] (Ioo 0 (edge y)).indicator H := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_
    by_cases h : v < edge y
    · rw [indicator_of_mem (show v ∈ Ioo 0 (edge y) from ⟨hv,h⟩), clip,
        min_eq_left ((edge_iff hv hy).mp h).le, raw, fKer]
      simp only [H, mul_neg, ← sub_eq_add_neg]
      ring
    · rw [indicator_of_notMem (show v ∉ Ioo 0 (edge y) from fun h' => h h'.2),
        clip, min_eq_right (le_of_not_gt (mt (edge_iff hv hy).mpr h)), raw_endpoint _ hv]
  refine ⟨((integrable_indicator_iff measurableSet_Ioo).mpr hH).integrableOn.congr he.symm, ?_⟩
  rw [integral_congr_ae he, setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right Ioo_subset_Ioi_self]
  unfold H
  rw [integral_sub hg hh, integral_const_mul, integral_const_mul]
  rfl

lemma backward_gInt {K : ℝ → ℝ} (hK : Measurable K) (hi : IntegrableOn K (Ioi 0))
    {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun v => K v * gKer (y * (-v))) (Ioo 0 (edge y)) := by
  have hh : IntegrableOn K (Ioo 0 (edge y)) := hi.mono_set Ioo_subset_Ioi_self
  apply Integrable.mono' ((Integrable.norm hh).mul_const 12)
    (Measurable.aestronglyMeasurable (by fun_prop))
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun v hv => ?_
  rw [norm_mul, Real.norm_eq_abs (gKer _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply gKer_backward
  · linarith [(edge_lt hy).mp hv.2]
  · exact mul_nonpos_of_nonneg_of_nonpos hy.le (neg_nonpos.mpr hv.1.le)

def backwardG (K : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ v in Ioo (0:ℝ) (edge y), K v * gKer (y * (-v))

private lemma clipSlope_integral {K : ℝ → ℝ} (hK : Measurable K)
    (hi : IntegrableOn K (Ioi 0)) {y : ℝ} (hy : 0 < y) :
    (∫ v in Ioi (0 : ℝ), clipSlope K y v) =
      backwardG K y - 4 * ∫ v in Ioo (0 : ℝ) (edge y), K v := by
  have hh : IntegrableOn K (Ioo 0 (edge y)) := hi.mono_set Ioo_subset_Ioi_self
  rw [clipSlope, setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right
    Ioo_subset_Ioi_self]
  simp_rw [mul_sub, mul_comm (K _) (4:ℝ)]
  rw [integral_sub (backward_gInt hK hi hy) (hh.const_mul 4), integral_const_mul]
  rfl

private lemma clip_deriv {K : ℝ → ℝ} (hK : Measurable K) (hi : IntegrableOn K (Ioi 0))
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t => ∫ v in Ioi (0 : ℝ), clip K t v)
      (backwardG K y - 4 * ∫ v in Ioo (0 : ℝ) (edge y), K v) y := by
  rw [← clipSlope_integral hK hi hy]
  have hmeas : Measurable (clipSlope K y) :=
    Measurable.indicator (by fun_prop) measurableSet_Ioo
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (x₀ := y)
    (μ := volume.restrict (Ioi (0:ℝ))) (F := clip K) (F' := clipSlope K y)
    (bound := fun v => 16 * ‖K v‖) hy
    (Eventually.of_forall fun t => (clip_meas hK t).aestronglyMeasurable)
    (clip_integral hi hy).1 hmeas.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => clip_lip K hv)
    ((Integrable.norm hi).const_mul 16) ?_).2
  have hne : ∀ᵐ v : ℝ, v ≠ edge y := by simp [ae_iff]
  filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioi] with v hne' hv
  exact clip_D K hv hy hne'

lemma edge_D {y : ℝ} (hy : 0 < y) : HasDerivAt edge (-(edge y) / y) y := by
  have hd := (hasDerivAt_const y (1 : ℝ)).div ((hasDerivAt_id' y).const_mul 2)
    (by positivity : 2*y ≠ 0)
  convert hd using 1
  unfold edge
  field_simp
  ring

lemma cumulative_D {K : ℝ → ℝ} (hK : Measurable K) (hi : IntegrableOn K (Ioi 0))
    {b : ℝ} (hb : 0 < b) (hc : ContinuousAt K b) :
    HasDerivAt (fun t => ∫ v in Ioo (0 : ℝ) t, K v) (K b) b := by
  have hint : IntervalIntegrable K volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mpr (hi.mono_set Ioo_subset_Ioi_self)
  have hd := intervalIntegral.integral_hasDerivAt_right hint
    hK.stronglyMeasurable.stronglyMeasurableAtFilter hc
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hb] with t ht
  rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]

/-- The term from the moving endpoint is exactly minus four times v K(v). -/
theorem backward_D {K : ℝ → ℝ} (hK : Measurable K) (hi : IntegrableOn K (Ioi 0))
    {y : ℝ} (hy : 0 < y) (hc : ContinuousAt K (edge y)) :
    HasDerivAt (fun t => t * backward K t)
      (backwardG K y - 4 * edge y * K (edge y)) y := by
  have h₁ := clip_deriv hK hi hy
  have h₂ := ((hasDerivAt_id' y).const_mul 4).fun_mul
    ((cumulative_D hK hi (edge_pos hy) hc).comp y (edge_D hy))
  have h := h₁.add h₂
  let A := ∫ v in Ioo (0 : ℝ) (edge y), K v
  have he : backwardG K y - 4 * A +
      (4 * 1 * A + 4 * y * (K (edge y) * (-edge y / y))) =
      backwardG K y - 4 * edge y * K (edge y) := by
    field_simp
    ring
  change HasDerivAt _ (backwardG K y - 4 * A +
      (4 * 1 * A + 4 * y * (K (edge y) * (-edge y / y)))) y at h
  rw [he] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hy] with t ht
  change t * backward K t = (∫ v in Ioi (0:ℝ), clip K t v) +
    4 * t * ∫ v in Ioo (0:ℝ) (edge t), K v
  rw [(clip_integral hi ht).2, sub_add_cancel]

end WeightedHilbert.RegularGrid
