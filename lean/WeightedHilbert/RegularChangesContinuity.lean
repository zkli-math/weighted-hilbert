import Mathlib.MeasureTheory.Integral.DominatedConvergence
import WeightedHilbert.RegularProfilesRecursion

/-!
# Continuity of the regular prices

At zero the moving upper endpoint in the backward integral tends to
infinity. Extend the integrand at zero by its pointwise limit and
apply dominated convergence. The price uses this integral multiplied
by y, so its prescribed value at zero is unchanged.
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace WeightedHilbert.RegularChanges
open Stopping Regular

variable {n : ℕ} {f : ℝ → ℝ}

lemma forward_continuous (hm : Measurable f) (hi : IntegrableOn f (Ioi 0)) :
    ContinuousOn (forward f) (Icc 0 1) := by
  refine continuousOn_of_dominated (F := fun y v : ℝ => f v / (1+y*v)^2)
    (μ := volume.restrict (Ioi (0 : ℝ))) ?_ ?_ (Integrable.norm hi) ?_
  · intro y _
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · intro y hy
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_
    have h : 0 ≤ y*v := mul_nonneg hy.1 (le_of_lt hv)
    rw [norm_div, Real.norm_eq_abs ((1+y*v)^2), abs_of_nonneg (sq_nonneg _)]
    exact div_le_self (norm_nonneg _) (by nlinarith [sq_nonneg (y*v)])
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_
    intro y hy
    have hn : (1 + y * v)^2 ≠ 0 := by
      have h := mul_nonneg hy.1 (le_of_lt hv)
      positivity
    exact continuousWithinAt_const.div (Continuous.continuousWithinAt (by fun_prop)) hn

private def cut (f : ℝ → ℝ) (y : ℝ) : ℝ → ℝ :=
  {v | y*v < 1/2}.indicator (fun v => f v / (1-y*v)^2)

private lemma cut_continuousAt (f : ℝ → ℝ) {v y : ℝ} (h : y*v ≠ 1/2) :
    ContinuousAt (fun x => cut f x v) y := by
  have hmul : Tendsto (fun x => x*v) (𝓝 y) (𝓝 (y*v)) :=
    tendsto_id.mul tendsto_const_nhds
  rcases lt_or_gt_of_ne h with h|h
  · have hden : (1-y*v)^2 ≠ 0 := pow_ne_zero 2 (by linarith)
    have hg : ContinuousAt (fun x => f v / (1-x*v)^2) y :=
      continuousAt_const.div (by fun_prop) hden
    apply hg.congr
    filter_upwards [hmul.eventually_lt tendsto_const_nhds h] with x hx
    rw [cut, indicator_of_mem (show v ∈ {v | x*v < 1/2} from hx)]
  · apply (show ContinuousAt (fun _ : ℝ => (0 : ℝ)) y from continuousAt_const).congr
    filter_upwards [tendsto_const_nhds.eventually_lt hmul h] with x hx
    rw [cut, indicator_of_notMem (show v ∉ {v | x*v < 1/2} from not_lt.mpr hx.le)]

private lemma cut_continuous (hm : Measurable f) (hi : IntegrableOn f (Ioi 0)) :
    ContinuousOn (fun y => ∫ v in Ioi (0 : ℝ), cut f y v) (Icc 0 1) := by
  intro y hy
  refine tendsto_integral_filter_of_dominated_convergence
    (F := cut f) (f := cut f y) _ ?_ ?_ ((Integrable.norm hi).const_mul 4) ?_
  · refine Eventually.of_forall fun x => Measurable.aestronglyMeasurable ?_
    unfold cut
    exact Measurable.indicator (by fun_prop) (measurableSet_lt (by fun_prop) measurable_const)
  · refine Eventually.of_forall fun x => Eventually.of_forall fun v => ?_
    by_cases hv : x*v < 1/2
    · rw [cut, indicator_of_mem (show v ∈ {v | x*v < 1/2} from hv), norm_div,
        Real.norm_eq_abs ((1-x*v)^2), abs_of_nonneg (sq_nonneg _)]
      have h : 1/4 ≤ (1-x*v)^2 := by nlinarith [sq_nonneg (x*v-1/2)]
      calc
        _ ≤ ‖f v‖ / (1/4) := div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) h
        _ = _ := by ring
    · rw [cut, indicator_of_notMem (show v ∉ {v | x*v < 1/2} from hv), norm_zero]
      positivity
  · have h : ∀ᵐ v : ℝ ∂volume, v ≠ 1/(2*y) := by simp [ae_iff]
    filter_upwards [ae_restrict_of_ae h] with v hv
    have hne : y*v ≠ 1/2 := by
      intro he
      have hn : y ≠ 0 := by intro h; simp [h] at he
      apply hv
      rw [eq_div_iff (by positivity : 2*y ≠ 0)]
      linarith
    exact (cut_continuousAt f hne).continuousWithinAt

private lemma cut_integral (f : ℝ → ℝ) {y : ℝ} (hy : 0 < y) :
    (∫ v in Ioi (0 : ℝ), cut f y v) = backward f y := by
  have hs : Ioi (0 : ℝ) ∩ {v | y*v < 1/2} = Ioo 0 (1/(2*y)) := by
    ext v
    simp only [mem_inter_iff, mem_Ioi, mem_setOf_eq, mem_Ioo, lt_div_iff₀
      (by positivity : 0 < 2*y)]
    exact and_congr_right fun _ => by constructor <;> intro h <;> linarith
  rw [cut, setIntegral_indicator (measurableSet_lt (by fun_prop) measurable_const), hs]
  rfl

lemma J_continuous {u : Fin n → ℂ} (hmax : IsPhaseMax (grid n) 1 u)
    (hm : ∀ i, 0 < mass u i) (i : Fin n) :
    ContinuousOn (fun y => y * J₀ (mass u) i y) (Icc 0 1) := by
  have hf := forward_continuous (measurable_K _ _) (K_int hmax hm i)
  have hb := cut_continuous (measurable_K _ _) (K_int hmax hm i.rev)
  apply (continuousOn_id.mul (hf.add hb)).congr
  intro y hy
  rcases hy.1.eq_or_lt with h|h
  · simp [← h]
  · change y * J₀ (mass u) i y = y * (forward (K (mass u) i) y +
      ∫ v in Ioi (0 : ℝ), cut (K (mass u) i.rev) y v)
    rw [cut_integral _ h]
    rfl

/-- Price continuity at every point, including the endpoints and all
changes of formula. -/
theorem P_continuous {u : Fin n → ℂ} (hmax : IsPhaseMax (grid n) 1 u)
    (hm : ∀ i, 0 < mass u i) (D : ℝ) (i : Fin n) :
    ContinuousOn (P (mass u) D i) (Icc 0 1) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.reverseInduction with
    | last =>
      exact (continuousOn_const (c := D)).congr fun y _ => P_last _ _ rfl _
    | cast i ih =>
      have h₁ : ContinuousOn (fun y : ℝ => 1/(1+y)) (Icc 0 1) :=
        continuousOn_const.div (by fun_prop) (fun y hy => by linarith [hy.1])
      have h₂ : ContinuousOn (fun y : ℝ => y/(1+y)) (Icc 0 1) :=
        continuousOn_id.div (by fun_prop) (fun y hy => by linarith [hy.1])
      have h₃ : MapsTo (fun y : ℝ => y/(1+y)) (Icc 0 1) (Icc 0 1) := by
        intro y hy
        have h : 0 < 1+y := by linarith [hy.1]
        exact ⟨div_nonneg hy.1 h.le, (div_le_one h).mpr (by linarith)⟩
      apply ((J_continuous hmax hm i.succ).add (h₁.mul (ih.comp h₂ h₃))).congr
      intro y hy
      rcases hy.1.eq_or_lt with h|h
      · simp [← h]
      · rw [P_next _ _ (j := i.succ) rfl h, B, J_one]
        rfl

end WeightedHilbert.RegularChanges
