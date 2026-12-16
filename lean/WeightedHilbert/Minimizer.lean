import WeightedHilbert.CurveBend

/-!
# Movement of the minimizer when the proportion varies

The choice is made only for convenience. Wherever it is used,
existence and uniqueness have already been proved. The quadratic
lower bound at the limiting share forces convergence of the
minimizers. The exact equation for their derivatives gives the slope
of this inverse function, without using an implicit function theorem.
-/
noncomputable section
open Filter Topology Set
namespace WeightedHilbert.Mixture
open scoped Classical

variable {p t a μ : ℝ}

def minimizer (p : ℝ) := if h : ∃ t, Balanced p t then h.choose else 0

theorem minimizer_near (h : Crossing a μ) : ∀ᶠ p in 𝓝 (share a), Balanced p (minimizer p) := by
  filter_upwards [balanced_near h] with p hp
  rw [minimizer,dif_pos hp]
  exact hp.choose_spec

lemma change_average (p q t : ℝ) :
    average p t = average q t + (p-q)*(curve 42 t-curve 43 t) := by
  unfold average
  ring

lemma change_tilt (p q t : ℝ) :
    tilt p t = tilt q t + (p-q)*slopeGap t := by
  unfold tilt slopeGap
  ring

theorem Balanced.displacement (ht : Balanced p t) (h : Crossing a μ) :
    (t-a)^2 ≤ 7*|p-share a| := by
  have h₁ : average p t ≤ μ := ht.minimal.2 ⟨a,h.pos,average_eq h p⟩
  rw [change_average p (share a)] at h₁
  have h₂ : |curve 42 t-curve 43 t| ≤ 1 := by
    have hl := ht.point.digits 42 (Or.inl rfl)
    have hr := ht.point.digits 43 (Or.inr rfl)
    unfold Pencil.ε at hl hr
    rw [abs_le]
    constructor <;> linarith only [hl.1,hl.2,hr.1,hr.2]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (abs_nonneg (p-share a))
  rw [← abs_mul,mul_one] at h₃
  linarith only [average_lower h ht.point,h₁,(abs_le.mp h₃).1]

theorem minimizer_limit (h : Crossing a μ) :
    Tendsto minimizer (𝓝[≠] (share a)) (𝓝[≠] a) := by
  have hn := (minimizer_near h).filter_mono
    (nhdsWithin_le_nhds (s := {share a}ᶜ))
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hc : ContinuousAt (fun p => 7*|p-share a|) (share a) := by fun_prop
    have he : ∀ᶠ p in 𝓝 (share a), 7*|p-share a| < ε^2 :=
      hc.eventually (gt_mem_nhds (by simpa using pow_pos hε 2))
    filter_upwards [hn,he.filter_mono nhdsWithin_le_nhds] with p hp hδ
    have hh := (hp.displacement h).trans_lt hδ
    rw [Real.dist_eq]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rwa [sq_abs])
  · filter_upwards [hn,self_mem_nhdsWithin] with p hp hne
    change minimizer p ≠ a
    intro he
    have hc := hp.cancel
    rw [he,change_tilt p (share a),(share_balances h.test).cancel,zero_add] at hc
    exact mul_ne_zero (sub_ne_zero.mpr hne) (slopeGap_pos h.test).ne' hc

theorem minimizer_rate (h : Crossing a μ) :
    Tendsto (fun p => (minimizer p-a)/(p-share a)) (𝓝[≠] (share a))
      (𝓝 (-slopeGap a/bend a)) := by
  have hm := minimizer_limit h
  have hl := (hasDerivAt_iff_tendsto_slope.mp (tilt_derivative h.test)).comp hm
  have hc : ContinuousAt slopeGap a :=
    (speed_continuous (Or.inl rfl) h.test).sub (speed_continuous (Or.inr rfl) h.test)
  have hr := hc.tendsto.comp (hm.mono_right nhdsWithin_le_nhds)
  refine (hr.neg.div hl (bend_pos h).ne').congr' ?_
  filter_upwards [(minimizer_near h).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin,hm.eventually self_mem_nhdsWithin,hl.eventually_ne (bend_pos h).ne']
    with p hp hp' hne he
  change -slopeGap (minimizer p)/slope (tilt (share a)) a (minimizer p) = _
  have hp₀ : p-share a ≠ 0 := sub_ne_zero.mpr hp'
  have ht₀ : minimizer p-a ≠ 0 := sub_ne_zero.mpr hne
  simp only [Function.comp_apply] at he
  rw [div_eq_div_iff he hp₀,slope_def_field,(share_balances h.test).cancel,sub_zero,
    mul_div_cancel₀ _ ht₀]
  have hh := hp.cancel
  rw [change_tilt p (share a)] at hh
  linarith

end WeightedHilbert.Mixture
