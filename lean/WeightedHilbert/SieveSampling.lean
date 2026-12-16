import WeightedHilbert.SieveKernel

/-!
# Sampling a continuous function with the geometric kernel

First isolate one multiple of 2π strictly between the endpoints,
then add adjacent intervals.
-/

noncomputable section
open Filter MeasureTheory Real Set
open scoped Topology
namespace WeightedHilbert.Sieve

variable {l r : ℝ} {f : ℝ → ℝ}

/-- The first term controls the neighbourhood where f is nearly constant.
The second controls the remainder of the compact interval. -/
theorem majorant (hf : Continuous f) (hl : l ∈ Ioo (-P) 0) (hr : r ∈ Ioo 0 P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc l r, |f t - f 0| ≤ ε + C * vanish t := by
  let R := Icc l r ∩ {t | ε ≤ |f t - f 0|}
  have hR : IsCompact R :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  have hg (t : ℝ) (ht : t ∈ R) : 0 < vanish t := by
    apply vanish_pos (abs_lt.mpr ⟨hl.1.trans_le ht.1.1,ht.1.2.trans_lt hr.2⟩)
    intro he
    have h' : ε ≤ |f t - f 0| := ht.2
    simp only [he,sub_self,abs_zero] at h'
    exact hε.not_ge h'
  obtain ⟨C,hC⟩ := hR.exists_bound_of_continuousOn
    (show ContinuousOn (fun t => |f t - f 0|/vanish t) R from
      ((hf.sub continuous_const).abs.continuousOn).div continuous_vanish.continuousOn
        fun t ht => (hg t ht).ne')
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro t ht
  by_cases h : ε ≤ |f t - f 0|
  · have hm : t ∈ R := ⟨ht,h⟩
    refine le_add_of_nonneg_of_le hε.le ((div_le_iff₀ (hg t hm)).mp ?_)
    exact (le_abs_self _).trans ((show |(|f t - f 0| / vanish t)| ≤ C by
      simpa only [Real.norm_eq_abs] using hC t hm).trans (le_abs_self C))
  · exact le_add_of_le_of_nonneg (le_of_not_ge h)
      (mul_nonneg (abs_nonneg _) (Complex.normSq_nonneg _))

theorem kernel_comparison (hf : Continuous f) (hlr : l ≤ r) {ε C : ℝ}
    (hc : 0 ≤ C) (h : ∀ t ∈ Icc l r, |f t - f 0| ≤ ε + C * vanish t) (m : ℕ) :
    |(∫ t in l..r, f t * kernel m t) - f 0 * (∫ t in l..r, kernel m t)| ≤
      ε * (∫ t in l..r, kernel m t) + (r-l)*(C*(4/(P*m))) := by
  have hk := continuous_kernel m
  have hb := (hf.mul hk).intervalIntegrable l r (μ := volume)
  have hh := (show Continuous (fun t => f 0 * kernel m t) from
    continuous_const.mul hk).intervalIntegrable l r (μ := volume)
  have hin : Continuous (fun t => ε * kernel m t) := continuous_const.mul hk
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub hb hh]
  apply (intervalIntegral.abs_integral_le_integral_abs hlr).trans
  calc
    _ ≤ ∫ t in l..r, ε*kernel m t + C*(4/(P*m)) := by
      apply intervalIntegral.integral_mono_on hlr (hb.sub hh).abs
        ((hin.add continuous_const).intervalIntegrable _ _)
      intro t ht
      rw [← sub_mul,abs_mul,abs_of_nonneg (kernel_nonneg m t)]
      refine (mul_le_mul_of_nonneg_right (h t ht) (kernel_nonneg _ _)).trans ?_
      rw [add_mul,mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (leakage m t) hc)
    _ = _ := by
      rw [intervalIntegral.integral_add (hin.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const,smul_eq_mul]

theorem one_peak (hf : Continuous f) (hl : l ∈ Ioo (-P) 0) (hr : r ∈ Ioo 0 P) :
    Tendsto (fun m => ∫ t in l..r, f t * kernel m t) atTop (𝓝 (f 0)) := by
  have hs := single_mass hl hr
  have hd : Tendsto (fun m => (∫ t in l..r, f t * kernel m t) -
      f 0 * (∫ t in l..r, kernel m t)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨C,hc,h⟩ := majorant hf hl hr (half_pos hε)
    have hj := (hs.const_mul (ε/2)).add
      ((leakage_limit.const_mul C).const_mul (r-l))
    rw [mul_one,mul_zero,mul_zero,add_zero] at hj
    filter_upwards [hj.eventually_lt_const (half_lt_self hε)] with m hm
    rw [Real.dist_eq,sub_zero]
    exact (kernel_comparison hf (hl.2.trans hr.1).le hc h m).trans_lt hm
  simpa only [sub_add_cancel,zero_add,mul_one] using hd.add (hs.const_mul (f 0))

theorem shifted_peak (hf : Continuous f) (hl : l ∈ Ioo (-P) 0) (hr : r ∈ Ioo 0 P)
    (n : ℕ) :
    Tendsto (fun m => ∫ t in (P*n+l)..(P*n+r), f t * kernel m t)
      atTop (𝓝 (f (P*n))) := by
  have he := one_peak (show Continuous (fun t => f (P*n+t)) by fun_prop) hl hr
  simp only [add_zero] at he
  apply he.congr'
  apply Eventually.of_forall
  intro m
  dsimp only
  rw [← intervalIntegral.integral_comp_add_left (fun t => f t * kernel m t) (P*n)]
  simp only [add_comm (P*n),kernel_shift]

theorem sampling (hf : Continuous f) (hl : l ∈ Ioo (-P) 0) (hr : r ∈ Ioo 0 P)
    (n : ℕ) :
    Tendsto (fun m => ∫ t in l..(P*n+r), f t * kernel m t)
      atTop (𝓝 (∑ k ∈ Finset.range (n+1), f (P*k))) := by
  induction n generalizing r with
  | zero => simpa using one_peak hf hl hr
  | succ n ih =>
    have ha : P+l ∈ Ioo 0 P := ⟨by linarith [hl.1],by linarith [hl.2]⟩
    rw [Finset.sum_range_succ]
    apply ((ih ha).add (shifted_peak hf hl hr (n+1))).congr'
    apply Eventually.of_forall
    intro m
    rw [show P*n+(P+l) = P*((n+1:ℕ):ℝ)+l by push_cast;ring]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hf.mul (continuous_kernel m)).intervalIntegrable _ _)
      ((hf.mul (continuous_kernel m)).intervalIntegrable _ _)

end WeightedHilbert.Sieve
