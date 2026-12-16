import WeightedHilbert.BearingMixedProfile

/-!
# Moving half-line endpoints

The common half-line is estimated by an integrable function. Only a
pointwise bound is needed on the strip between the two endpoints.
-/
noncomputable section
open Set MeasureTheory Filter
namespace WeightedHilbert.Bearing.Mixed
variable {c d M : ℝ} {f g u : ℝ → ℝ}

lemma truncate_int (hf : AEMeasurable f) (hu : Integrable u)
    (h : ∀ t, t < c → |f t| ≤ u t) :
    Integrable ((Iio c).indicator f) := by
  refine IntegrableOn.integrable_indicator (Integrable.mono' hu.integrableOn hf.aestronglyMeasurable.restrict
    (ae_restrict_of_forall_mem measurableSet_Iio ?_)) measurableSet_Iio
  intro t ht
  exact (Real.norm_eq_abs _).trans_le (h t ht)

lemma truncate_compare (hf : Integrable ((Iio c).indicator f))
    (hg : Integrable ((Iio d).indicator g)) (hu : Integrable u)
    (hu' : ∀ t, 0 ≤ u t) (hM : 0 ≤ M)
    (hfg : ∀ t, t < c → t < d → |f t-g t| ≤ u t)
    (h₁ : ∀ t, d ≤ t → t < c → |f t| ≤ M)
    (h₂ : ∀ t, c ≤ t → t < d → |g t| ≤ M) :
    |(∫ t, (Iio c).indicator f t) - ∫ t, (Iio d).indicator g t| ≤
      (∫ t, u t) + |c-d| * M := by
  let v := (uIcc c d).indicator fun _ => M
  have hv : Integrable v :=
    (integrableOn_const (μ := volume) measure_Icc_lt_top.ne).integrable_indicator measurableSet_uIcc
  have he : (∫ t, v t) = |c-d| * M := by
    unfold v
    rw [integral_indicator measurableSet_uIcc,setIntegral_const,smul_eq_mul]
    rcases le_total c d with h|h
    · rw [uIcc_of_le h,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr h),
        abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    · rw [uIcc_of_ge h,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr h),
        abs_of_nonneg (sub_nonneg.mpr h)]
  rw [← he,← integral_add hu hv,← integral_sub hf hg]
  refine le_trans abs_integral_le_integral_abs
    (integral_mono (hf.sub hg).abs (hu.add hv) fun t => ?_)
  have hv' : 0 ≤ v t := indicator_nonneg (fun _ _ => hM) t
  change |(Iio c).indicator f t - (Iio d).indicator g t| ≤ u t + v t
  simp only [indicator,mem_Iio]
  split_ifs with hc hd hd
  · exact (hfg _ hc hd).trans (le_add_of_nonneg_right hv')
  · have h : t ∈ uIcc c d := mem_uIcc.mpr (Or.inr ⟨not_lt.mp hd,hc.le⟩)
    rw [sub_zero,show v t = M from indicator_of_mem h _]
    exact (h₁ _ (not_lt.mp hd) hc).trans (le_add_of_nonneg_left (hu' t))
  · have h : t ∈ uIcc c d := mem_uIcc.mpr (Or.inl ⟨not_lt.mp hc,hd.le⟩)
    rw [zero_sub,abs_neg,show v t = M from indicator_of_mem h _]
    exact (h₂ _ (not_lt.mp hc) hd).trans (le_add_of_nonneg_left (hu' t))
  · simpa using add_nonneg (hu' t) hv'

lemma measurable_kernel (p q : ℝ) : Measurable (kernel p q) := by unfold kernel;fun_prop

lemma measurable_stop : Measurable Stopping.F := by unfold Stopping.F;fun_prop

/-- Kernel identity with the endpoint singularities explicitly excluded. -/
lemma kernel_eq {x y t : ℝ} (hx : t ≠ x) (hy : t ≠ y) :
    kernel x y t = (y-x)/((t-y)*(t-x)) := by
  have := sub_ne_zero.mpr hx
  have := sub_ne_zero.mpr hy
  unfold kernel
  field_simp
  ring

lemma inverse_diff {x y t : ℝ} (hx : t ≠ x) (hy : t ≠ y) :
    |1/(t-y)-1/(t-x)| = |y-x| / (|t-y| * |t-x|) := by
  change |kernel x y t| = _
  rw [kernel_eq hx hy,abs_div,abs_mul]

end WeightedHilbert.Bearing.Mixed
