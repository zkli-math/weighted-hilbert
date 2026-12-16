import WeightedHilbert.SievePerturb

/-!
# From sampling to a continuous mean square

Choose the mesh size so that the frequencies fit without wrap-around.
Translate the sampling grid through one mesh interval and integrate.
The result is an exact integral with no limiting Riemann sum.
-/

noncomputable section
open Real Filter MeasureTheory
namespace WeightedHilbert.Sieve
open Dirichlet

variable {ι : Type} [Fintype ι] {x b : ι → ℝ}

theorem grid_exists (hb : Admissible x b) {T : ℝ} (ht : 0 < T) :
    ∃ (n : ℕ) (r : ℝ), 0 < n ∧ 0 < r ∧ P*r*n = T ∧
      Circular (fun i => r*x i) (fun i => r*b i) := by
  have hp := P_pos
  have hlim : Tendsto (fun n : ℕ => T / (P*n)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hp)
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i,
      T/(P*n)*b i < 1/2 ∧ T/(P*n)*|x i| < 1/4 := by
    apply eventually_all.mpr
    intro i
    exact ((hlim.mul_const (b i)).eventually_lt_const (by norm_num)).and
      ((hlim.mul_const |x i|).eventually_lt_const (by norm_num))
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and hall).exists
  let r := T / (P*n)
  have hr : 0 < r := by unfold r; positivity
  have hs (i : ι) : |r*x i| < 1/4 := by rw [abs_mul,abs_of_pos hr]; exact (h i).2
  refine ⟨n,r,hn,hr,by unfold r; field_simp,fun i => mul_pos hr (hb.pos i),
    fun i => (h i).1.le.trans (by norm_num),?_⟩
  intro i j hij k
  by_cases hk : k = 0
  · rw [hk,Int.cast_zero,add_zero,← mul_sub,abs_mul,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (hb.sep i j hij) hr.le
  have hk' : 1 ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hbx : r*b i < 1/2 := (h i).1
  have hsum : |(k:ℝ)| ≤ |r*x i-r*x j+k| + |r*x i-r*x j| := by
    simpa only [add_sub_cancel_left] using abs_sub (r*x i-r*x j+k) (r*x i-r*x j)
  linarith only [hsum,hk',hbx,abs_sub (r*x i) (r*x j),hs i,hs j]

theorem scaled_samples (x : ι → ℝ) (u : ι → ℂ) (n : ℕ) (r t : ℝ) :
    sample (fun i => r*x i) (rotate x u t) n =
      ∑ k ∈ Finset.range n, energyAt x u (t+P*r*k) := by
  apply Finset.sum_congr rfl
  intro k _
  have he : rotate (fun i => r*x i) (rotate x u t) (P*k) =
      rotate x (rotate x u t) (P*r*k) := by
    funext j
    unfold rotate
    congr 2
    push_cast
    ring
  rw [energyAt,he,rotate_rotate]
  rfl

theorem scaled_weight (b : ι → ℝ) (u : ι → ℂ) (r : ℝ) :
    W (fun i => r*b i) u = W b u / r := by
  simp only [W,weight,Finset.sum_div,div_div,mul_comm r]

theorem average_samples (x : ι → ℝ) (u : ι → ℂ) (n : ℕ) (r : ℝ) :
    (∫ t in (0:ℝ)..P*r, ∑ k ∈ Finset.range n, energyAt x u (t+P*r*k)) =
      ∫ t in (0:ℝ)..P*r*n, energyAt x u t := by
  have hc := continuous_energy x u
  rw [intervalIntegral.integral_finset_sum
    (fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hs := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => P*r*k) (n := n) (μ := volume)
    (fun k _ => hc.intervalIntegrable _ _)
  simp only [Nat.cast_zero,mul_zero] at hs
  rw [← hs]
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_comp_add_right,zero_add,Nat.cast_add_one,mul_add,mul_one,
    add_comm (P*r)]

theorem Upper.mean {A : ℝ} (h : Upper A 0) : MeanUpper (π*A) := by
  intro I _ x b hb u T ht
  obtain ⟨n,r,hn,hr,he,hcir⟩ := grid_exists hb ht
  have hp := P_pos
  have hs (t : ℝ) :
      ∑ k ∈ Finset.range n, energyAt x u (t+P*r*k) ≤ n*total u + A * (W b u / r) := by
    have hu := h _ _ hcir (rotate x u t) n hn
    rwa [scaled_samples,sub_zero,total_rotate,weight_rotate,scaled_weight] at hu
  have hm := intervalIntegral.integral_mono_on (mul_pos hp hr).le
    (Continuous.intervalIntegrable (show Continuous
      (fun t => ∑ k ∈ Finset.range n, energyAt x u (t+P*r*k)) by
       have := continuous_energy x u
       fun_prop) _ _)
    (continuous_const.intervalIntegrable _ _)
    (μ := volume) (fun t _ => hs t)
  rw [average_samples,he,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hm
  refine hm.trans_eq ?_
  rw [← he]
  unfold P
  field_simp

/-- The weak one-sided large sieve bound already implies Hilbert's inequality. -/
theorem Upper.works {A : ℝ} (h : Upper A 0) : Works (π*A) :=
  mean_iff.mp h.mean

end WeightedHilbert.Sieve
