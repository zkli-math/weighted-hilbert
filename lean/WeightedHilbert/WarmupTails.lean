import Mathlib.Analysis.Complex.ExponentialBounds
import WeightedHilbert.WarmupBounds

/-! The two tail estimates used in Appendix B. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace WeightedHilbert.Warmup

def base (v : ℝ) : ℝ := rate (v^2)

lemma base_pos {v : ℝ} (hv : 0 < v) : 0 < base v := rate_pos (by positivity)

lemma base_cost {v : ℝ} (hv : 0 < v) :
    cost base v = log (1+v^2) / v^2 := by
  rw [cost, base, rate_cost (by positivity)]

lemma base_tail {s : Set ℝ} (hs : MeasurableSet s) (hs' : s ⊆ Ioi 0)
    {f g : ℝ → ℝ} {A B : ℝ}
    (hf : IntegrableOn f s) (hg : IntegrableOn g s)
    (ha : ∀ v ∈ s, cost base v ≤ f v) (hb : ∀ v ∈ s, base v ≤ g v)
    (hA : (∫ v in s, f v) = A) (hB : (∫ v in s, g v) = B) :
    Bounds base s A (fun _ => 5 * B) := by
  have hp (v : ℝ) (hv : v ∈ s) := base_pos (hs' hv)
  have hi : IntegrableOn base s := by
    refine Integrable.mono' hg ?_ (ae_restrict_of_forall_mem hs fun v hv => ?_)
    · exact (show Measurable base by unfold base rate; fun_prop).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (hp v hv)]
      exact hb v hv
  have hj : IntegrableOn (cost base) s := by
    refine Integrable.mono' hf ?_ (ae_restrict_of_forall_mem hs fun v hv => ?_)
    · exact (show Measurable (cost base) by unfold cost Stopping.F base rate; fun_prop
        ).aestronglyMeasurable
    · have hn : 0 ≤ cost base v := by
        rw [base_cost (hs' hv)]
        exact div_nonneg (log_nonneg (le_add_of_nonneg_right (sq_nonneg v))) (sq_nonneg v)
      rw [Real.norm_eq_abs, abs_of_nonneg hn]
      exact ha v hv
  refine ⟨hs', hp, hi, hj, (setIntegral_mono_on hj hf hs ha).trans_eq hA, ?_⟩
  intro y hy
  have h : IntegrableOn (fun v => 5 * g v) s := hg.const_mul (5 : ℝ)
  have h' : ∀ v ∈ s, base v * kernel y v ≤ 5 * g v := by
    intro v hv
    rw [mul_comm]
    exact mul_le_mul (kernel_bounds hy (hs' hv)).2 (hb v hv) (hp v hv).le (by norm_num)
  apply (setIntegral_mono_on (kernel_int hs hs' hi hy) h hs h').trans
  rw [integral_const_mul, hB]

lemma log_sq_le (v : ℝ) : log (1+v^2) ≤ v^2 := by
  simpa using log_le_sub_one_of_pos (by positivity : 0 < 1+v^2)

lemma log_sq_large {v : ℝ} (hv : 1 ≤ v) : log (1+v^2) ≤ 1 + 2*log v := by
  have hp : 0 < v := by linarith
  calc
    _ ≤ log (2*v^2) := log_le_log (by positivity) (by nlinarith)
    _ ≤ _ := by
      rw [log_mul (by norm_num) (by positivity), log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]

lemma near_tail {e : ℝ} (he : 0 < e) (he' : e ≤ 1) :
    Bounds base (Ioc 0 e) e (fun _ => 5 * (e * (3 - 2*log e))) := by
  have hf : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 e) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hL : IntegrableOn log (Ioc 0 e) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le he.le).mp
      intervalIntegral.intervalIntegrable_log'
  have hg : IntegrableOn (fun v : ℝ => 1 - 2*log v) (Ioc 0 e) :=
    hf.sub (hL.const_mul (2 : ℝ))
  apply base_tail measurableSet_Ioc Ioc_subset_Ioi_self hf hg
  · intro v hv
    have hp : 0 < v := hv.1
    rw [base_cost hp, div_le_iff₀ (by positivity), one_mul]
    exact log_sq_le v
  · intro v hv
    have hp : 0 < v := hv.1
    have h := log_sq_large (one_le_inv₀ hp |>.mpr (hv.2.trans he'))
    rw [base, rate, one_div, ← inv_pow]
    rw [log_inv] at h
    linarith only [h]
  · rw [setIntegral_const, volume_real_Ioc, sub_zero, max_eq_left he.le, smul_eq_mul, mul_one]
  · rw [integral_sub hf (hL.const_mul (2 : ℝ)), integral_const_mul,
      setIntegral_const, volume_real_Ioc, sub_zero, max_eq_left he.le, smul_eq_mul,
      ← intervalIntegral.integral_of_le he.le, integral_log_from_zero_of_pos he]
    ring

lemma far_majorant {M : ℝ} (hM : 1 ≤ M) :
    IntegrableOn (fun v => (1+2*log v)/v^2) (Ioi M) ∧
    (∫ v in Ioi M, (1+2*log v)/v^2) = (3+2*log M)/M := by
  have hp : 0 < M := by linarith
  have hd : ∀ x ∈ Ici M,
      HasDerivAt (fun v => -((3+2*log v)/v)) ((1+2*log x)/x^2) x := by
    intro x hx
    have hx' := hp.trans_le hx
    have hl := (Real.hasDerivAt_log hx'.ne').const_mul (2 : ℝ)
    convert (((hasDerivAt_const x (3 : ℝ)).add hl).div (hasDerivAt_id' x) hx'.ne').neg
      using 1
    simp only [Pi.add_apply]
    field_simp
    ring
  have hn : ∀ x ∈ Ioi M, 0 ≤ (1+2*log x)/x^2 := by
    intro x hx
    have hl := log_nonneg (hM.trans (le_of_lt hx))
    positivity
  have ht : Tendsto (fun v : ℝ => -((3+2*log v)/v)) atTop (𝓝 0) := by
    have t : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have u : Tendsto (fun x : ℝ => 3 / x) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (3 : ℝ)
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero, neg_zero] using
      (u.add (t.const_mul (2 : ℝ))).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn ht, zero_sub, neg_neg]

lemma far_tail {M : ℝ} (hM : 1 ≤ M) :
    Bounds base (Ioi M) ((3+2*log M)/M) (fun _ => 5 * (1/M)) := by
  have hp : 0 < M := by linarith
  obtain ⟨h₁,h₂⟩ := far_majorant hM
  obtain ⟨h₃,h₄⟩ := inverse_square_tail hp
  refine base_tail measurableSet_Ioi (Ioi_subset_Ioi hp.le) h₁ h₃ ?_ ?_ h₂ h₄
  · intro v hv
    rw [base_cost (hp.trans hv)]
    exact div_le_div_of_nonneg_right (log_sq_large (hM.trans (le_of_lt hv))) (sq_nonneg _)
  · intro v hv
    unfold base rate
    simpa using log_le_sub_one_of_pos (by positivity : 0 < 1 + 1/v^2)

def left : ℝ := (2^17 : ℝ)⁻¹
def right : ℝ := 2^15

lemma left_pos : 0 < left := by norm_num [left]
lemma left_le : left ≤ 1 := by norm_num [left]
lemma right_ge : 1 ≤ right := by norm_num [right]

lemma tails_A : left + ((3+2*log right)/right) ≤ 0.001 := by
  unfold left right
  rw [log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

lemma tails_J : 5 * (left * (3 - 2*log left)) + 5 * (1/right) ≤ 0.00125 := by
  unfold left right
  rw [log_inv, log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

end WeightedHilbert.Warmup
