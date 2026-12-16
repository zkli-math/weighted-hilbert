import WeightedHilbert.BearingBandInFit

/-!
# A signed truncated sum on one block

The truncation is by index difference, so exactly the same pairs
are present in the observed and fitted sums. There are at most
43² terms before the truncation.
-/
noncomputable section
open Finset
namespace WeightedHilbert.Bearing.Band.Inside
open Profile

variable {n : ℕ} {x b : Fin n → ℝ} {B : Block b} {a μ t : ℝ} {γ : ℂ}

def pairBound (x : Fin n → ℝ) (u : Fin n → ℂ) (a : ℝ) (B : Block b) (γ : ℂ) (t : ℝ) :=
  2 * (t * weightB u B + blockError u a B γ / t) + 2 * 10^6 * Polar.shapeB x u a B

lemma bound_nn (h : Polar.Setup x b a μ) (u : Fin n → ℂ) (B : Block b)
    (γ : ℂ) (ht : 0 < t) : 0 ≤ pairBound x u a B γ t := by
  have hW := h.weight_nn u B
  have hE : 0 ≤ blockError u a B γ := sum_nonneg fun _ _ => sq_nonneg _
  have hS := h.shape_nn u B
  unfold pairBound
  positivity

lemma pair_le (h : Polar.Setup x b a μ) (u : Fin n → ℂ) (hγ : ‖γ‖ = 1)
    (ht : 0 < t) (K : ℕ) (i j : Fin B.len) :
    |term x u K (B.site i) (B.site j) -
        (weightB u B / Mixture.total B.len a) * term (grid B.len) (target a) K i j| ≤
      pairBound x u a B γ t := by
  have hguard : (B.site i < B.site j ∧ (B.site j).val ≤ (B.site i).val + K) ↔
      (i < j ∧ j.val ≤ i.val+K) := by
    rw [Fin.lt_def,Fin.lt_def,Block.val,Block.val]
    omega
  rw [term,term,if_congr hguard rfl rfl]
  split_ifs with hh
  · change |cross (u (B.site i)) (u (B.site j)) / (x (B.site j) - x (B.site i)) -
        (weightB u B / Mixture.total B.len a) *
        (cross (target a i) (target a j) / (grid B.len j-grid B.len i))| ≤ _
    rw [cross_eq h.nearest.pos,← fit_cross (B := B) h u hγ i j]
    have hi := fit_le (B := B) h u hγ i
    have hj := fit_le (B := B) h u hγ j
    have hp := change_pair ht (scaled_le (B := B) h.nearest.pos u j) hi
      (fit_error (B := B) u a γ i) (fit_error (B := B) u a γ j)
    have hg := factor_close (B := B) h.mono h.nearest.toAdmissible hh.1
    have hd := factor_range h.mono h.nearest.toAdmissible (site_lt (B := B) hh.1)
    exact (change_factor hd hg (cross_two hi hj) hp).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Polar.Setup.distortion_le u B) (by norm_num)))
  rw [mul_zero,sub_zero,abs_zero]
  exact bound_nn h u B γ ht

lemma double_sum {k : ℕ} (hk : k ≤ 43) {d : ℝ} (hd : 0 ≤ d) (f : Fin k → Fin k → ℝ)
    (h : ∀ i j, |f i j| ≤ d) : |∑ i, ∑ j, f i j| ≤ 2000 * d := by
  have he : |∑ i, ∑ j, f i j| ≤ ∑ _ : Fin k, ∑ _ : Fin k, d := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h i j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  rw [← mul_assoc,← sq] at he
  have ht : (k:ℝ)^2 ≤ 2000 :=
    (pow_le_pow_left₀ (by positivity) (show (k:ℝ) ≤ 43 by exact_mod_cast hk) 2).trans
      (by norm_num)
  exact he.trans (mul_le_mul_of_nonneg_right ht hd)

lemma block_le (h : Polar.Setup x b a μ) (u : Fin n → ℂ) (hγ : ‖γ‖ = 1)
    (ht : 0 < t) (K : ℕ) (B : Block b) :
    |within x u K B - weightB u B * value B.len a K| ≤
      2000 * pairBound x u a B γ t := by
  rw [value,← mul_div_assoc,mul_div_right_comm,within,partialSum,mul_sum,← sum_sub_distrib]
  simp only [mul_sum,← sum_sub_distrib]
  exact double_sum (k := B.len) (by have := B.active; omega)
    (bound_nn h u B γ ht) _ (pair_le (B := B) h u hγ ht K)

end WeightedHilbert.Bearing.Band.Inside
