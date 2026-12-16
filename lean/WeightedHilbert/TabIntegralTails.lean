import WeightedHilbert.TabIntegralParts

/-! The common tails of all tabulated exponents, with separate estimates for each kernel. -/
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace WeightedHilbert.Tab.IntCheck
open Stopping Warmup

def eps : ℝ := (2^22 : ℝ)⁻¹
def cap : ℝ := (2^33 : ℝ)
def alpha : ℝ := 3.1121
def beta : ℝ := 0.06

def small (v : ℝ) : ℝ := -log (alpha*v^2)
def large (v : ℝ) : ℝ := 1/(beta*v^2)

def nearA : ℝ := alpha * eps / (1-alpha*eps^2)
def nearP : ℝ := eps * (2 + log (1/(alpha*eps^2)))
def nearM : ℝ := (1/(1-eps)^2) * nearP

def farA : ℝ := (2+log (beta*cap^2))/cap + 1/(3*beta*cap^3)
def farP : ℝ := 1/(beta*cap)
def farM : ℝ := 4 * farP

lemma eps_pos : 0 < eps := by norm_num [eps]
lemma eps_lt : eps < 1 := by norm_num [eps]
lemma alpha_pos : 0 < alpha := by norm_num [alpha]
lemma cap_pos : 0 < cap := by norm_num [cap]
lemma beta_pos : 0 < beta := by norm_num [beta]
lemma alpha_eps : alpha * eps^2 < 1 := by norm_num [alpha, eps]
lemma beta_cap : 1 ≤ beta * cap^2 := by norm_num [beta, cap]

lemma small_cost {v : ℝ} (hv : v ∈ Ioc 0 eps) :
    0 < small v ∧ cost small v ≤ alpha / (1-alpha*eps^2) := by
  have ha := alpha_pos
  have hv' : 0 < v := hv.1
  have hp : 0 < alpha * v^2 := by positivity
  have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv'.le hv.2 2) ha.le
  have ht := alpha_eps
  have h := hx.trans_lt ht
  refine ⟨neg_pos.mpr (log_neg hp h), ?_⟩
  have hh : 0 < 1-alpha*v^2 := by linarith
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hh)
  rw [log_inv] at hl
  rw [cost, small, F, neg_neg, exp_log hp]
  apply le_trans (div_le_div_of_nonneg_right hl (sq_nonneg _))
  calc
    _ = alpha / (1-alpha*v^2) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left ha.le (sub_pos.mpr ht) (by linarith)

lemma small_integral :
    IntegrableOn small (Ioc 0 eps) ∧ (∫ v in Ioc 0 eps, small v) = nearP := by
  have hp := eps_pos
  have ha := alpha_pos
  have he : EqOn small (fun v => -log alpha - 2*log v) (Ioc 0 eps) := by
    intro v hv
    have hv' : 0 < v := hv.1
    rw [small, log_mul ha.ne' (by positivity), log_pow]
    push_cast
    ring
  have hc : IntegrableOn (fun _ => -log alpha) (Ioc 0 eps) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hl : IntegrableOn log (Ioc 0 eps) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).mp
      intervalIntegral.intervalIntegrable_log'
  refine ⟨(integrableOn_congr_fun he measurableSet_Ioc).mpr
    (hc.sub (hl.const_mul (2:ℝ))), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc he,
    integral_sub hc (hl.const_mul (2:ℝ)), integral_const_mul,
    setIntegral_const, volume_real_Ioc, sub_zero, max_eq_left hp.le, smul_eq_mul,
    ← intervalIntegral.integral_of_le hp.le, integral_log_from_zero_of_pos hp,
    nearP, one_div, log_inv, log_mul ha.ne' (by positivity), log_pow]
  push_cast
  ring

lemma small_kernel {y v : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) (hv : v ∈ Ioc 0 eps) :
    negWeight y v ≤ 1/(1-eps)^2 := by
  have he := sub_pos.mpr eps_lt
  unfold negWeight
  by_cases hm : v ∈ Iic (1/(2*y))
  · rw [indicator_of_mem hm]
    have hv' : y*v ≤ eps := (mul_le_of_le_one_left hv.1.le hy.2).trans hv.2
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ he.le
      (sub_le_sub_left hv' 1) 2)
  · rw [indicator_of_notMem hm]
    positivity

lemma small_part :
    Part small (Ioc 0 eps) nearA (fun _ => nearP) (fun _ => nearM) := by
  obtain ⟨hi,he⟩ := small_integral
  have hc : IntegrableOn (fun _ : ℝ => alpha / (1-alpha*eps^2)) (Ioc 0 eps) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine tail_part measurableSet_Ioc Ioc_subset_Ioi_self hi
    (fun _ hv => (small_cost hv).1) hc ?_ (fun _ hv => (small_cost hv).2) he ?_
    (fun _ hy _ hv => small_kernel hy hv) rfl
  · unfold cost F small
    fun_prop
  · rw [setIntegral_const, volume_real_Ioc, sub_zero, max_eq_left eps_pos.le,
      smul_eq_mul, nearA]
    ring

lemma F_large {k : ℝ} (hk : 0 < k) : F k ≤ k-log k := by
  have hp := exp_pos (-k)
  have h : k * exp (-k) ≤ 1-exp (-k) := by
    have ht := mul_le_mul_of_nonneg_right (add_one_le_exp k) hp.le
    rw [← exp_add, add_neg_cancel, exp_zero] at ht
    linarith
  have hl := log_le_log (mul_pos hk hp) h
  rw [log_mul hk.ne' hp.ne', log_exp] at hl
  unfold F
  linarith

lemma large_cost {v : ℝ} (hv : 0 < v) :
    cost large v ≤ (log (beta*v^2) + 1/(beta*v^2))/v^2 := by
  have hb := beta_pos
  have h := F_large (by positivity : 0 < 1/(beta*v^2))
  rw [one_div, log_inv] at h
  unfold cost large
  rw [one_div]
  exact div_le_div_of_nonneg_right (by linarith only [h]) (sq_nonneg _)

lemma large_integral :
    IntegrableOn large (Ioi cap) ∧ (∫ v in Ioi cap, large v) = farP := by
  obtain ⟨hi,he⟩ := inverse_square_tail cap_pos
  have eq : large = fun v => (1/beta) * (1/v^2) := by
    ext v
    rw [large, div_mul_div_comm, one_mul]
  rw [eq, integral_const_mul, he, farP, div_mul_div_comm, one_mul]
  exact ⟨hi.const_mul _,rfl⟩

def primitive (v : ℝ) : ℝ :=
  -((2+log (beta*v^2))/v + 1/(3*beta*v^3))

def density (v : ℝ) : ℝ := (log (beta*v^2) + 1/(beta*v^2))/v^2

lemma primitive_deriv (v : ℝ) (hv : 0 < v) : HasDerivAt primitive (density v) v := by
  have hb := beta_pos
  have h₁ := ((hasDerivAt_id' v).pow 2).const_mul beta
  have h₂ := (h₁.log (by positivity : beta*v^2 ≠ 0)).const_add 2
  have h₃ := h₂.div (hasDerivAt_id' v) hv.ne'
  have h₄ := ((hasDerivAt_id' v).pow 3).const_mul (3*beta)
  have h₅ := (hasDerivAt_const v (1:ℝ)).div h₄ (by positivity : 3*beta*v^3 ≠ 0)
  convert (h₃.add h₅).neg using 1
  simp only [density, Pi.pow_apply]
  push_cast
  field_simp
  ring

lemma primitive_zero : Tendsto primitive atTop (𝓝 0) := by
  have hb := beta_pos
  have t : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have i := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have h := (((i.const_mul (2+log beta)).add (t.const_mul (2:ℝ))).add
    ((i.pow 3).const_mul (1/(3*beta)))).neg
  simp only [mul_zero, add_zero, zero_pow (by decide : 3 ≠ 0), neg_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
  rw [primitive, log_mul hb.ne' (by positivity), log_pow]
  push_cast
  ring

lemma large_part :
    Part large (Ioi cap) farA (fun _ => farP) (fun _ => farM) := by
  have hb := beta_pos
  have hc := cap_pos
  have hd : ∀ v ∈ Ici cap, HasDerivAt primitive (density v) v :=
    fun v hv => primitive_deriv v (hc.trans_le hv)
  have hn (v : ℝ) (hv : v ∈ Ioi cap) : 0 ≤ density v := by
    have hp := hc.trans hv
    have hL := log_nonneg (beta_cap.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le (le_of_lt hv) 2) hb.le))
    unfold density
    positivity
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd hn primitive_zero
  have he := integral_Ioi_of_hasDerivAt_of_nonneg' hd hn primitive_zero
  rw [zero_sub, primitive, neg_neg] at he
  obtain ⟨hm,hp⟩ := large_integral
  refine tail_part measurableSet_Ioi (Ioi_subset_Ioi hc.le) hm ?_ hi ?_
    (fun _ hv => large_cost (hc.trans hv)) hp he
    (fun _ hy _ _ => (negWeight_bounds hy.1).2) rfl
  · intro v hv
    have h := hc.trans hv
    unfold large
    positivity
  · unfold cost large F
    fun_prop

end WeightedHilbert.Tab.IntCheck
