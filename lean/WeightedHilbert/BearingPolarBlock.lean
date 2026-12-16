import WeightedHilbert.BearingPolarPairs

/-!
# Reconstructing the scaled coefficients

At a site in a retained block first rotate the coefficient at its
given modulus, then change the modulus to the model value. On a
discarded block the elementary bound on the distance between two
phases suffices. Both bounds use the original coefficients.
-/
noncomputable section
open Finset
open scoped Classical
namespace WeightedHilbert.Bearing.Polar
open Profile

variable {n : ℕ} {x b : Fin n → ℝ} {u v : Fin n → ℂ} {a μ : ℝ}
    {B : Block b} {T : Block b → ℝ}

def adjacentCost (x : Fin n → ℝ) (u : Fin n → ℂ) (T : Block b → ℝ) (B : Block b) :=
  if B ∈ retained x b u then weightB u B * T B else 0

def estimates (x b : Fin n → ℝ) (a : ℝ) (u v : Fin n → ℂ) (T : Block b → ℝ) :=
  ∀ B ∈ retained x b u, 0 ≤ T B ∧ Adjacent a v B (T B)

lemma amplitude (t : ℝ) (z : ℂ) :
    z / (↑(√t) : ℂ) = (↑(√(Complex.normSq z / t)) : ℂ) * unit z := by
  rw [Real.sqrt_div (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _),Complex.ofReal_div,div_mul_eq_mul_div,unit_mul]

lemma scalar_dist (r s : ℝ) (z : ℂ) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖(↑r : ℂ)*z - (↑s : ℂ)*w‖^2 ≤ 2 * (r^2 * ‖z-w‖^2 + (r-s)^2) := by
  refine (triangle_sq _ ((↑r : ℂ)*w) _).trans_eq ?_
  rw [← mul_sub,← sub_mul,← Complex.ofReal_sub,norm_mul,norm_mul,hw,mul_one,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,
      sq_abs,sq_abs]

lemma coarse (z : ℂ) {w : ℂ} (hw : ‖w‖ = 1) : ‖unit z - w‖^2 ≤ 4 := by
  have hz : ‖unit z‖ ≤ 1 := by
    by_cases h : z = 0
    · simp [unit,h]
    exact (unit_norm h).le
  have h := (norm_sub_le (unit z) w).trans (show ‖unit z‖ + ‖w‖ ≤ 2 by linarith only [hz,hw])
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by norm_num)

namespace Setup
variable (h : Setup x b a μ)
include h

lemma site_error (u : Fin n → ℂ) {γ : ℂ} (hγ : ‖γ‖ = 1) (i : Fin B.len) :
    ‖u (B.site i) / (↑(Real.sqrt (b (B.site i))) : ℂ) -
      γ * (↑(rms (B.weights u) (B.model a)) : ℂ) * target a i‖^2 ≤
        2 * (B.weights u i * ‖unit (u (B.site i)) - γ * modelUnit a i‖^2 +
          deviation (B.weights u) (B.model a) i) := by
  have hw : ‖γ * modelUnit a i‖ = 1 := by
    rw [norm_mul,hγ,model_norm (B := B) h.crossing.test,one_mul]
  have ht : 0 ≤ (∑ j, B.weights u j) / (∑ j, B.model a j) :=
    div_nonneg (h.weight_nn u B)
      (sum_nonneg fun j _ => ((B.model_range h.crossing.test).pos j).le)
  have he : deviation (B.weights u) (B.model a) i =
      (√(B.weights u i) - rms (B.weights u) (B.model a) * √(B.model a i))^2 := by
    rw [deviation,mul_div_right_comm,Real.sqrt_mul ht,rms]
  have hc : γ * (↑(rms (B.weights u) (B.model a)) : ℂ) * target a i =
      (↑(rms (B.weights u) (B.model a) * √(B.model a i)) : ℂ) * (γ * modelUnit a i) := by
    rw [model_scale B,Complex.ofReal_mul]
    ring
  have hv : u (B.site i) / (↑(√(b (B.site i))) : ℂ) =
      (↑(√(B.weights u i)) : ℂ) * unit (u (B.site i)) := amplitude (b (B.site i)) _
  rw [he,hc,hv]
  refine (scalar_dist _ _ _ hw).trans_eq ?_
  rw [Real.sq_sqrt (h.point_nn _ _)]

lemma low_cost (u v : Fin n → ℂ) (B : Block b) : shapeB x u a B ≤ cost x u v a B :=
  (le_add_of_nonneg_right (h.shape_nn (blend u v 1) B)).trans
    (le_add_of_nonneg_right (h.shape_nn (blend u v Complex.I) B))

lemma cost_nn (u v : Fin n → ℂ) (B : Block b) : 0 ≤ cost x u v a B :=
  (h.shape_nn u B).trans (h.low_cost u v B)

lemma adj_nn (ht : estimates x b a u v T) (B : Block b) : 0 ≤ adjacentCost x u T B := by
  unfold adjacentCost
  split_ifs with hB
  · exact mul_nonneg (h.weight_nn _ _) (ht _ hB).1
  exact le_rfl

lemma site_phase (p : Partner x b μ u v) (ht : estimates x b a u v T) (i : Fin B.len) :
    B.weights u i * ‖unit (u (B.site i)) - phaseChoice x u v a B * modelUnit a i‖^2 ≤
      2 * (10^7 * cost x u v a B + 2000 * adjacentCost x u T B) := by
  have hw : B.weights u i ≤ weightB u B :=
    single_le_sum (f := B.weights u) (fun j _ => h.point_nn u j) (mem_univ i)
  refine (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans ?_
  by_cases hB : B ∈ retained x b u
  · rw [adjacentCost,if_pos hB]
    exact h.phase_le p hB (ht _ hB).1 (ht _ hB).2 i
  have hγ : ‖phaseChoice x u v a B * modelUnit a i‖ = 1 := by
    rw [norm_mul,h.choice_norm p,model_norm (B := B) h.crossing.test,one_mul]
  refine (mul_le_mul_of_nonneg_left (coarse _ hγ) (h.weight_nn _ _)).trans ?_
  rw [adjacentCost,if_neg hB]
  linarith only [h.discarded hB,h.low_cost u v B,h.cost_nn u v B]

lemma block_bound (p : Partner x b μ u v) (ht : estimates x b a u v T) (B : Block b) :
    blockError u a B (phaseChoice x u v a B) ≤
      10^10 * cost x u v a B + 10^6 * adjacentCost x u T B := by
  have hc := h.cost_nn u v B
  have hT := h.adj_nn ht B
  let d := 10^8 * cost x u v a B + 10^4 * adjacentCost x u T B
  have h₁ : blockError u a B (phaseChoice x u v a B) ≤ ∑ _ : Fin B.len, d := by
    refine sum_le_sum fun i _ => (h.site_error (B := B) u (h.choice_norm p B) i).trans ?_
    unfold d
    linarith only [h.site_phase (B := B) p ht i,h.dev_le (B := B) u i,
      h.low_cost u v B,hc,hT]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
  have hn : (B.len : ℝ) ≤ 43 := by exact_mod_cast (show B.len ≤ 43 by have := B.active; omega)
  refine h₁.trans ((mul_le_mul_of_nonneg_right hn (show 0 ≤ d by unfold d; positivity)).trans ?_)
  unfold d
  linarith only [hc,hT]

end Setup
end WeightedHilbert.Bearing.Polar
