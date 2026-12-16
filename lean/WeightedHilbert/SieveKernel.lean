import WeightedHilbert.SieveBasic

/-!
# Localization of periodic copies

The normalized squared geometric sum is nonnegative, integrates to one
on every period and has a uniform O(1/m) bound away from multiples of
the period. Here we give the elementary proof for the intervals needed
by the sampling argument.
-/

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace WeightedHilbert.Sieve
open Dirichlet

def kernel (m : ℕ) (t : ℝ) := energyAt (nodes m) 1 t / (P*m)

def vanish (t : ℝ) := Complex.normSq (Complex.exp (Complex.I*t) - 1)

theorem continuous_kernel (m : ℕ) : Continuous (kernel m) :=
  (continuous_energy _ _).div_const _

theorem kernel_nonneg (m : ℕ) (t : ℝ) : 0 ≤ kernel m t :=
  div_nonneg (Complex.normSq_nonneg _) (mul_nonneg P_pos.le (by positivity))

theorem continuous_vanish : Continuous vanish := by unfold vanish; fun_prop

theorem vanish_zero : vanish 0 = 0 := by simp [vanish]

theorem vanish_pos {t : ℝ} (ht : |t| < P) (hne : t ≠ 0) : 0 < vanish t := by
  apply Complex.normSq_pos.mpr
  intro he
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp he)
  have h : t = (k:ℝ)*P := by
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [hk,P]
    push_cast
    ring
  have hn : k ≠ 0 := by rintro rfl; simp [hne] at h
  rw [h,abs_mul,abs_of_pos P_pos] at ht
  exact ht.not_ge (le_mul_of_one_le_left P_pos.le (by exact_mod_cast Int.one_le_abs hn))

theorem rotate_period (m : ℕ) (t : ℝ) :
    rotate (nodes m) 1 (t+P) = rotate (nodes m) 1 t := by
  rw [← rotate_rotate]
  funext k
  rw [rotate]
  have he : Complex.I * (P:ℂ) * (nodes m k:ℂ) = (k.val : ℂ) * (2*π*Complex.I) := by
    unfold nodes P
    push_cast
    ring
  rw [he,Complex.exp_nat_mul_two_pi_mul_I,mul_one]

theorem kernel_period (m : ℕ) (t : ℝ) : kernel m (t+P) = kernel m t := by
  simp only [kernel,energyAt,rotate_period]

theorem kernel_shift (m n : ℕ) (t : ℝ) : kernel m (t+P*n) = kernel m t := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_add_one,mul_add,mul_one,← add_assoc,kernel_period,ih]

theorem full_mass {m : ℕ} (hm : 0 < m) (t : ℝ) :
    (∫ x in t..t+P, kernel m x) = 1 := by
  have h := mean_interval (nodes_admissible m) 1 t (t+P)
  have he : total (1 : Fin m → ℂ) = m := by simp [total,mass]
  rw [rotate_period,sub_self,add_sub_cancel_left,he,sub_eq_zero] at h
  unfold kernel
  rw [intervalIntegral.integral_div,h,div_self (mul_pos P_pos (by positivity)).ne']

theorem geometric (m : ℕ) (t : ℝ) :
    (∑ k, rotate (nodes m) 1 t k) * (Complex.exp (Complex.I*t) - 1) =
      Complex.exp (Complex.I*t)^m - 1 := by
  have he (k : Fin m) :
      rotate (nodes m) 1 t k = Complex.exp (Complex.I*t)^k.val := by
    rw [rotate,Pi.one_apply,one_mul,nodes,Complex.ofReal_natCast,mul_comm,
      Complex.exp_nat_mul]
  simp only [he]
  rw [Fin.sum_univ_eq_sum_range (fun k => Complex.exp (Complex.I*t)^k),geom_sum_mul]

theorem leakage (m : ℕ) (t : ℝ) :
    vanish t * kernel m t ≤ 4 / (P * m) := by
  unfold kernel
  rw [← mul_div_assoc,mul_comm (vanish t)]
  apply div_le_div_of_nonneg_right _ (mul_nonneg P_pos.le (by positivity))
  rw [energyAt,vanish,← Complex.normSq_mul,geometric,Complex.normSq_eq_norm_sq]
  have hh := norm_sub_le (Complex.exp (Complex.I*t)^m) 1
  have he : ‖Complex.exp (Complex.I*t)‖ = 1 := by
    rw [mul_comm,Complex.norm_exp_ofReal_mul_I]
  rw [norm_pow,he,one_pow,norm_one] at hh
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans (by norm_num)

theorem leakage_limit :
    Tendsto (fun m : ℕ => 4 / (P * m)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop P_pos)

theorem away {l r : ℝ} (hl : l ∈ Ioo 0 P) (hr : r ∈ Ioo 0 P) :
    Tendsto (fun m => ∫ t in l..r, kernel m t) atTop (𝓝 0) := by
  have hp (t : ℝ) (ht : t ∈ uIcc l r) : 0 < vanish t := by
    have ht' : t ∈ Ioo 0 P :=
      ⟨(lt_min hl.1 hr.1).trans_le ht.1,ht.2.trans_lt (max_lt hl.2 hr.2)⟩
    exact vanish_pos (by rw [abs_of_pos ht'.1]; exact ht'.2) ht'.1.ne'
  obtain ⟨C,hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (show ContinuousOn (fun t => 1/vanish t) (uIcc l r) from
      continuousOn_const.div continuous_vanish.continuousOn (fun t ht => (hp t ht).ne'))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun m => norm_nonneg _)
    (g := fun m : ℕ => C * (4 / (P * m)) * |r-l|)
  · apply Eventually.of_forall
    intro m
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have h : t ∈ uIcc l r := uIoc_subset_uIcc ht
    have hc : 1 / vanish t ≤ C :=
      (le_abs_self _).trans (by simpa using hC t h)
    have hk : 1 ≤ C * vanish t := (div_le_iff₀ (hp t h)).mp hc
    rw [norm_of_nonneg (kernel_nonneg m t)]
    calc
      _ ≤ C * vanish t * kernel m t :=
        le_mul_of_one_le_left (kernel_nonneg _ _) hk
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (leakage m t)
          ((one_div_nonneg.mpr (hp t h).le).trans hc)
  · simpa only [mul_zero,zero_mul] using (leakage_limit.const_mul C).mul_const |r-l|

theorem single_mass {l r : ℝ} (hl : l ∈ Ioo (-P) 0) (hr : r ∈ Ioo 0 P) :
    Tendsto (fun m => ∫ t in l..r, kernel m t) atTop (𝓝 1) := by
  have hi : l+P ∈ Ioo 0 P := ⟨by linarith [hl.1],by linarith [hl.2]⟩
  have hm := (away hi hr).const_add 1
  rw [add_zero] at hm
  apply hm.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [← full_mass hm l]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((continuous_kernel m).intervalIntegrable _ _) ((continuous_kernel m).intervalIntegrable _ _)

end WeightedHilbert.Sieve
