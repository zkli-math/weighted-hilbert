import WeightedHilbert.RatePlacePack

/-!
# The placement and packing construction of Section 11

For each k ≥ 32 all k+1 dyadic scales are used. The explicit
first-power row bound tends to zero. The fourth-power bound has
an absolute constant, with no factor depending on the number of levels.
-/
noncomputable section
open Filter
namespace WeightedHilbert.Rate

namespace Placing

theorem constant_ge_two : 2 ≤ constant := by norm_num [constant]

theorem firstBound_tendsto : Tendsto firstBound atTop (nhds 0) := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 2
    (show (1:ℝ) < 15/8 by norm_num)).const_mul 20000
  simpa only [mul_zero, ← mul_div_assoc, firstBound] using ht

theorem placement_all {k : ℕ} (hk : 32 ≤ k) :
    ∃ t : Blocks k → ℝ,
      (∀ a b, a ≠ b → D k a.1 b.1 ≤ |t a - t b|) ∧
      Placed k constant (firstBound k) t radius := by
  obtain ⟨t,hc,hd⟩ := greedy k
  have hC : 1 ≤ constant := le_trans (by norm_num) constant_ge_two
  have hw := width_pos k
  have hr := R_pos k
  have hm := packed hk hc hd
  refine ⟨t,hd,hc,scale,?_,?_,?_,?_,fun i => (hm i).1,fun i => (hm i).2⟩
  · intro a b hab
    exact (D_large hk (Nat.le_of_lt_succ a.1.isLt)
      (Nat.le_of_lt_succ b.1.isLt)).trans (hd a b hab)
  · exact (cardinal k).trans (le_mul_of_one_le_left hw.le hC)
  · rw [total, gain, div_mul_eq_mul_div]
    have h0 : 0 ≤ ((k:ℝ)+1) * width k / R k := by positivity
    refine le_trans ?_ (le_mul_of_one_le_left h0 hC)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hw.le) hr.le
  · rw [total]
    have h0 : 0 ≤ gain k * width k := mul_nonneg (gain_pos (by omega)).le hw.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right constant_ge_two h0)
    rw [gain, div_mul_eq_mul_div, ← mul_div_assoc, ← mul_assoc]
    have hkr : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hw.le) hr.le

/-- The separation in (placed) with the original fractional exponents. -/
theorem placed {k : ℕ} (hk : 32 ≤ k) :
    ∃ t : Blocks k → ℝ, Placed k constant (firstBound k) t radius ∧
      ∀ a b, a ≠ b →
        R k / 256 * (max (radius a) (radius b)) ^ ((7:ℝ)/8) *
          (min (radius a) (radius b)) ^ ((1:ℝ)/8) ≤ |t a - t b| := by
  obtain ⟨t,hd,hp⟩ := placement_all hk
  refine ⟨t,hp,fun a b hab => le_trans ?_ (hd a b hab)⟩
  have hx : 0 ≤ max (radius a) (radius b) := (R_pos _).le.trans (le_max_left _ _)
  have hy : 0 ≤ min (radius a) (radius b) := le_min (R_pos _).le (R_pos _).le
  have h0 := mul_nonneg (mul_nonneg (base_pos k).le
    (Real.rpow_nonneg hx ((7:ℝ)/8))) (Real.rpow_nonneg hy ((1:ℝ)/8))
  apply (pow_le_pow_iff_left₀ h0 (D_pos _ _ _).le (by decide : (8:ℕ) ≠ 0)).mp
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hx, ← Real.rpow_mul_natCast hy,
    show (7:ℝ)/8 * (↑(8:ℕ):ℝ) = ((7:ℕ):ℝ) by norm_num,
    show (1:ℝ)/8 * (↑(8:ℕ):ℝ) = 1 by norm_num, Real.rpow_natCast, Real.rpow_one]
  exact placed_power k a.1 b.1

end Placing

theorem placement : Placement := by
  refine ⟨Placing.constant,le_trans (by norm_num) Placing.constant_ge_two,?_⟩
  intro ε hε
  filter_upwards [eventually_ge_atTop 32,
    Placing.firstBound_tendsto.eventually_lt tendsto_const_nhds hε] with k hk he
  obtain ⟨t,_,hp⟩ := Placing.placement_all hk
  exact ⟨Placing.Blocks k,inferInstance,inferInstance,t,Placing.radius,
    { hp with small := fun i => (hp.small i).trans he.le }⟩

end WeightedHilbert.Rate
