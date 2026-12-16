import WeightedHilbert.ExteriorSymmetry

/-!
# Evaluating the logarithmic derivative in real coordinates

After reflection the numerator begins with E, the sum of the residues
in our normalization. Its next coefficient is bounded by one finite test.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate
open scoped Classical
namespace WeightedHilbert.Exterior

variable {n : ℕ} {x t : ℝ} {v : Fin n → ℂ}

def second (v : Fin n → ℂ) (x : ℝ) := ∑ i, v i / ((x : ℂ) - grid n i)^2

namespace Seen

lemma first_re (h : Seen n x t) (hr : ∀ i, v i.rev = conj (v i)) :
    (cauchy (grid n) v 1 x).re = 1-t^2*B v (t^2) := by
  simp only [cauchy, Complex.ofReal_one, Complex.add_re, Complex.one_re, Complex.I_mul_re,
    Complex.im_sum, ← Complex.ofReal_sub, Complex.div_ofReal_im, ← sub_eq_add_neg]
  rw [average, B, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hr, Complex.conj_im, h.diff₁]

lemma first_im (h : Seen n x t) (hr : ∀ i, v i.rev = conj (v i)) :
    (cauchy (grid n) v 1 x).im = -t*A v (t^2) := by
  simp only [cauchy, Complex.ofReal_one, Complex.add_im, Complex.one_im, Complex.I_mul_im,
    Complex.re_sum, ← Complex.ofReal_sub, Complex.div_ofReal_re, zero_add]
  rw [average, A, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hr, Complex.conj_re, h.avg₁]

lemma second_re (h : Seen n x t) (hr : ∀ i, v i.rev = conj (v i)) :
    (second v x).re = t^2*(E v + t^2*J v (t^2)) := by
  simp only [second, Complex.re_sum, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
    Complex.div_ofReal_re]
  rw [average, E, J, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hr, Complex.conj_re, h.avg₂]

lemma second_im (h : Seen n x t) (hr : ∀ i, v i.rev = conj (v i)) :
    (second v x).im = -2*t^3 * U v (t^2) := by
  simp only [second, Complex.im_sum, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
    Complex.div_ofReal_im]
  rw [average, U, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hr, Complex.conj_im, h.diff₂]

theorem quotient (h : Seen n x t) (hr : ∀ i, v i.rev = conj (v i)) :
    speed (grid n) v x =
      t^2 * (E v + t^2 * numerator v (t^2)) / Complex.normSq (cauchy (grid n) v 1 x) := by
  change (second v x / cauchy (grid n) v 1 x).re = _
  rw [Complex.div_re, ← add_div, h.first_re hr, h.first_im hr,
    h.second_re hr, h.second_im hr, numerator]
  ring

theorem lower (h : Seen n x t) (hmax : IsPhaseMax (grid n) 1 v)
    (hr : ∀ i, mass v i.rev = mass v i) :
    1 + t^2*M v ≤ Complex.normSq (cauchy (grid n) v 1 x) := by
  rw [Phase.boundary (Regular.grid_order n).injective hmax (fun i => (h.before i).ne), one_pow]
  apply add_le_add_left
  rw [density, average (fun i => pole (grid n) (mass v) i x), M, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [pole, pole, hr, h.avg₂]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply le_add_of_nonneg_right
  have hn : 0 ≤ 3 - shift i ^ 2 * t ^ 2 := by
    nlinarith only [mul_pos (h.along i) (h.opposite i)]
  have hm : 0 ≤ mass v i := Complex.normSq_nonneg _
  positivity

end Seen

lemma speed_le {a : ℝ} (h : Seen n x t) (hmax : IsPhaseMax (grid n) 1 v)
    (hr : ∀ i, v i.rev = conj (v i)) (hE : E v ≤ a * ((n:ℝ)+1)) (ha : 0 < a)
    (hG : numerator v (t^2) + 1/108*M v^2 <
      a*((n:ℝ)+1)*(center n ^ 2 + M v) - 500)
    (hc : 0 ≤ a*((n:ℝ)+1)*center n ^ 2 - 500 - 1/108*M v^2) :
    speed (grid n) v x ≤ a*((n:ℝ)+1)*t^2 +
      (a*((n:ℝ)+1)*center n ^ 2 - 500 - 1/108*M v^2)*t^4 := by
  have hn := h.lower hmax (fun i => by simp [mass, hr])
  have hm : 0 ≤ M v := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  have hp := lt_of_lt_of_le (show 0 < 1+t^2*M v by positivity) hn
  let C := a*((n:ℝ)+1)*center n ^ 2 - 500 - 1/108*M v^2
  have hN : numerator v (t^2) ≤ C + a*((n:ℝ)+1)*M v := by
    unfold C
    linarith only [hG]
  rw [h.quotient hr]
  apply (div_le_iff₀ hp).mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by positivity))
  have ht := mul_le_mul_of_nonneg_left
    (add_le_add hE (mul_le_mul_of_nonneg_left hN (sq_nonneg t))) (sq_nonneg t)
  refine ht.trans ?_
  have h₀ : 0 ≤ C * M v * t^6 := mul_nonneg (mul_nonneg hc hm) (by positivity)
  unfold C at *
  linarith only [h₀]

end WeightedHilbert.Exterior

