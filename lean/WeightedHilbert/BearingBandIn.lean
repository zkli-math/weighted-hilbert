import WeightedHilbert.BearingBandInBlock

/-!
# Signed Hilbert sums within the marked blocks

The estimates are uniform in the number of sites and in the
truncation width, including zero. The profile bound controls the
kernel error and the phase estimate controls the coefficient error.
-/
noncomputable section
open Finset
namespace WeightedHilbert.Bearing.Band
open Profile

namespace Inside

variable {n : ℕ} {x b : Fin n → ℝ} {a μ C t : ℝ} {u : Fin n → ℂ}

lemma bound_sum (h : Polar.Setup x b a μ)
    {γ : Block b → ℂ} (hE : (∑ B, blockError u a B (γ B)) ≤ C * defect x b u μ)
    (ht : 0 < t) (ht' : t ≤ 1) :
    (∑ B, pairBound x u a B (γ B) t) ≤
      2 * (t * W b u + C * (defect x b u μ / t)) +
        2 * 10^6 * (10^18 * (defect x b u μ / t)) := by
  have hw : (∑ B : Block b, weightB u B) ≤ W b u :=
    Block.sum_le h.nearest.pos (size_nonneg h.nearest.pos u)
  have h₁ := mul_le_mul_of_nonneg_left hw ht.le
  have h₂ := div_le_div_of_nonneg_right hE ht.le
  rw [mul_div_assoc] at h₂
  have h₃ := (h.shape u).trans
    (mul_le_mul_of_nonneg_left (le_div_self (h.defect_nn u) ht ht') (by norm_num))
  unfold pairBound
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,← sum_div]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num))
    (mul_le_mul_of_nonneg_left h₃ (by norm_num))

lemma collect (h : Polar.Setup x b a μ) (hc : 0 < C)
    {γ : Block b → ℂ} (hγ : ∀ B, ‖γ B‖ = 1)
    (hE : (∑ B, blockError u a B (γ B)) ≤ C * defect x b u μ)
    (K : ℕ) (ht : 0 < t) (ht' : t ≤ 1) :
    |grouped x b u K - model b u a K| ≤
      (4000 + 4000*C + 4*10^27) * (t * W b u + defect x b u μ / t) := by
  rw [grouped,model,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h₁ := sum_le_sum (s := univ) fun B _ => block_le h u (hγ B) ht K B
  rw [← mul_sum] at h₁
  refine h₁.trans ((mul_le_mul_of_nonneg_left (bound_sum h hE ht ht') (by norm_num)).trans ?_)
  have hw := mul_nonneg ht.le (W_nonneg h.nearest.toAdmissible u)
  have hd := div_nonneg (h.defect_nn u) ht.le
  linarith only [hw,hd,mul_nonneg hc.le hw]

end Inside

/-- The contribution from pairs within the same marked block. -/
theorem inner {m : ℕ} {f : Tab.Data.Files} {a μ : ℝ}
    (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true) (hc : Crossing a μ) :
    Inner a μ := by
  obtain ⟨C,hC,hp⟩ := phases_of_checks hr ht hc
  refine ⟨4000 + 4000*C + 4*10^27,by positivity,?_⟩
  intro n x b hn hx hb u K t ht₀ ht₁
  obtain ⟨γ,hγ,hE⟩ := hp hn hx hb u
  exact Inside.collect (Polar.setup hr ht hc hn hx hb) hC hγ hE K ht₀ ht₁

end WeightedHilbert.Bearing.Band
