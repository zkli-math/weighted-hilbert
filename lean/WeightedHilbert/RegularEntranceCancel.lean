import WeightedHilbert.RegularEntranceMoment

/-!
# The cancellation at the moving endpoint

Appendix C.2. The linear terms cancel in the sum of the two kernels.
Neither linear term is integrated separately against the leading tail.
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace WeightedHilbert.RegularEntrance

def plus (u : ℝ) : ℝ := 1 / (1+u)^2 - 1 + 2*u

def minus (u : ℝ) : ℝ := (if u < 1/2 then 1 / (1-u)^2 else 0) - 1 - 2*u

def pair (u : ℝ) : ℝ := (plus u + minus u) / u^2

lemma plus_eq {u : ℝ} (hu : 0 ≤ u) :
    plus u = u^2 * ((3+2*u)/(1+u)^2) := by
  unfold plus
  field_simp
  ring

lemma minus_eq {u : ℝ} (hu : u < 1/2) :
    minus u = u^2 * ((3-2*u)/(1-u)^2) := by
  have h : 0 < 1-u := by linarith
  rw [minus, if_pos hu]
  field_simp
  ring

lemma plus_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ plus u := by
  rw [plus_eq hu]
  positivity

lemma minus_nonneg {u : ℝ} (hu : u < 1/2) : 0 ≤ minus u := by
  rw [minus_eq hu]
  have h : 0 < 3-2*u := by linarith
  positivity

private def early (u : ℝ) : ℝ := (3+2*u)/(1+u)^2 + (3-2*u)/(1-u)^2

private def late (u : ℝ) : ℝ := (1/(1+u)^2 - 2)/u^2

private def nearPrimitive (u : ℝ) : ℝ :=
  2*Real.log (1+u) - 1/(1+u) - 2*Real.log (1-u) + 1/(1-u)

private def farPrimitive (u : ℝ) : ℝ :=
  1/u - 1/(1+u) + 2*Real.log (1 + 1/u)

private lemma early_deriv {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1/2)) :
    HasDerivAt nearPrimitive (early u) u := by
  have ha : 0 < 1+u := by linarith [hu.1]
  have hb : 0 < 1-u := by linarith [hu.2]
  have hl := (hasDerivAt_id' u).const_add (1 : ℝ)
  have hr := (hasDerivAt_id' u).const_sub (1 : ℝ)
  have ho := hasDerivAt_const u (1 : ℝ)
  have hd := ((((hl.log ha.ne').const_mul 2).sub (ho.div hl ha.ne')).sub
    ((hr.log hb.ne').const_mul 2)).add (ho.div hr hb.ne')
  convert hd using 1
  unfold early
  field_simp
  ring

private lemma late_deriv {u : ℝ} (hu : u ∈ Ici ((1 : ℝ)/2)) :
    HasDerivAt farPrimitive (late u) u := by
  have hp : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have ha : 0 < 1+u := by positivity
  have hb : 0 < 1+1/u := by positivity
  have ho := hasDerivAt_const u (1 : ℝ)
  have hl := ho.div (hasDerivAt_id' u) hp.ne'
  have hd := (hl.sub (ho.div ((hasDerivAt_id' u).const_add (1 : ℝ)) ha.ne')).add
    (((hl.const_add 1).log hb.ne').const_mul 2)
  convert hd using 1
  unfold late
  simp only [Pi.div_apply]
  field_simp
  ring

private lemma early_integral :
    IntegrableOn pair (Ioo 0 (1/2)) ∧
    (∫ u in Ioo (0 : ℝ) (1/2), pair u) = 4/3 + 2*Real.log 3 := by
  have he : EqOn pair early (Ioo 0 (1/2)) := by
    intro u hu
    rw [pair, plus_eq hu.1.le, minus_eq hu.2, ← mul_add, mul_div_cancel_left₀ _
      (pow_ne_zero 2 hu.1.ne')]
    rfl
  have hc : ContinuousOn early (Icc 0 (1/2)) := by
    intro u hu
    have ha : 0 < 1+u := by linarith [hu.1]
    have hb : 0 < 1-u := by linarith [hu.2]
    apply ContinuousAt.continuousWithinAt
    unfold early
    fun_prop (disch := positivity)
  have hs : (0 : ℝ) ≤ 1/2 := by norm_num
  constructor
  · exact (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun he.symm measurableSet_Ioo
  · rw [setIntegral_congr_fun measurableSet_Ioo he, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := nearPrimitive) (fun u hu => early_deriv (by rwa [uIcc_of_le hs] at hu))
        (hc.intervalIntegrable_of_Icc hs)]
    have hlog : Real.log (1+1/2) - Real.log (1-1/2) = Real.log 3 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    unfold nearPrimitive
    norm_num at hlog ⊢
    linarith

private lemma late_integral :
    IntegrableOn pair (Ioi (1/2)) ∧
    (∫ u in Ioi ((1 : ℝ)/2), pair u) = -(4/3 + 2*Real.log 3) := by
  have he : EqOn pair late (Ioi (1/2)) := by
    intro u hu
    rw [pair, plus, minus, if_neg (not_lt.mpr (le_of_lt hu)), late]
    ring
  have hd : ∀ u ∈ Ici (1/2 : ℝ), HasDerivAt farPrimitive (late u) u :=
    fun _ hu => late_deriv hu
  have hn : ∀ u ∈ Ioi (1/2 : ℝ), late u ≤ 0 := by
    intro u hu
    have hp : 0 < u := lt_trans (by norm_num) hu
    have h : 1 / (1+u)^2 ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      nlinarith [sq_nonneg u]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have ht : Tendsto farPrimitive atTop (𝓝 0) := by
    have h₁ : Tendsto (fun u : ℝ => 1/u) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_inv_atTop_zero (𝕜 := ℝ)
    have h₂ : Tendsto (fun u : ℝ => 1/(1+u)) atTop (𝓝 0) := by
      simpa only [one_div] using
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id))
    have h₃ : Tendsto (fun u : ℝ => Real.log (1+1/u)) atTop (𝓝 0) := by
      simpa using ((h₁.const_add (1 : ℝ)).log (by norm_num))
    simpa only [sub_zero, mul_zero, add_zero] using ((h₁.sub h₂).add (h₃.const_mul 2))
  constructor
  · exact (integrableOn_Ioi_deriv_of_nonpos' hd hn ht).congr_fun he.symm measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi he, integral_Ioi_of_hasDerivAt_of_nonpos' hd hn ht]
    norm_num [farPrimitive]

/-- Cancellation of the two partial fraction integrals. -/
theorem pair_integral :
    IntegrableOn pair (Ioi 0) ∧ (∫ u in Ioi (0 : ℝ), pair u) = 0 := by
  have hi : IntegrableOn pair (Ioi 0) := by
    rw [← Ioo_union_Ici_eq_Ioi (by norm_num : (0 : ℝ) < 1/2)]
    exact early_integral.1.union ((integrableOn_Ici_iff_integrableOn_Ioi).mpr late_integral.1)
  refine ⟨hi, ?_⟩
  rw [split_tail hi (by norm_num : (0 : ℝ) < 1/2), early_integral.2, late_integral.2,
    add_neg_cancel]

theorem cancellation (a : ℝ) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun v => a * y^2 * pair (y*v)) (Ioi 0) ∧
    (∫ v in Ioi (0 : ℝ), a * y^2 * pair (y*v)) = 0 := by
  constructor
  · exact ((integrableOn_Ioi_comp_mul_left_iff pair 0 hy).mpr
      (by rw [mul_zero]; exact pair_integral.1)).const_mul _
  rw [integral_const_mul, integral_comp_mul_left_Ioi pair 0 hy, mul_zero, pair_integral.2,
    smul_zero, mul_zero]

end WeightedHilbert.RegularEntrance
