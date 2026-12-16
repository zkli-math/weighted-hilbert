import WeightedHilbert.BearingPolarUnit

/-!
# Two measurements of a relative phase

For unit z and w, the squared moduli of z+w and z+iw determine
the real and imaginary parts of z times the conjugate of w.
The estimate below permits the radii to vary from site to site.
-/
noncomputable section
open ComplexConjugate
namespace WeightedHilbert.Bearing.Polar

def test (z w ζ : ℂ) : ℝ := ‖z + ζ*w‖

lemma test_nn (z w ζ : ℂ) : 0 ≤ test z w ζ := norm_nonneg _

lemma test_le {z w ζ : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hζ : ‖ζ‖ = 1) :
    test z w ζ ≤ 2 := by
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul,hz,hw,hζ]
  norm_num

lemma real_part {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    test z w 1 ^ 2 = 2 + 2*(z*conj w).re := by
  rw [test,one_mul,Complex.sq_norm,Complex.normSq_add,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,hz,hw]
  ring

lemma imag_part {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    test z w Complex.I ^ 2 = 2 + 2*(z*conj w).im := by
  rw [test,Complex.sq_norm,Complex.normSq_add,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,hz,norm_mul,Complex.norm_I,hw,map_mul,Complex.conj_I]
  simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.I_re,Complex.I_im]
  ring

lemma from_square {r s t u : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hr' : r ≤ 2) (hs' : s ≤ 2)
    (ht : r^2 = 2 + 2*t) (hu : s^2 = 2 + 2*u) : (t-u)^2 ≤ 4 * (r-s)^2 := by
  have he : 2*(t-u) = (r+s)*(r-s) := by linarith only [ht,hu]
  have hh := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (add_nonneg hr hs) (add_le_add hr' hs') 2) (sq_nonneg (r-s))
  rw [← mul_pow,← he] at hh
  linarith only [hh]

lemma polarize {z w z' w' : ℂ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hz' : ‖z'‖ = 1) (hw' : ‖w'‖ = 1) :
    ‖z*conj w - z'*conj w'‖^2 ≤
      4 * ((test z w 1 - test z' w' 1)^2 +
        (test z w Complex.I - test z' w' Complex.I)^2) := by
  have hr := from_square (test_nn _ _ _) (test_nn _ _ _)
    (test_le hz hw norm_one) (test_le hz' hw' norm_one)
    (real_part hz hw) (real_part hz' hw')
  have hi := from_square (test_nn _ _ _) (test_nn _ _ _)
    (test_le hz hw Complex.norm_I) (test_le hz' hw' Complex.norm_I)
    (imag_part hz hw) (imag_part hz' hw')
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  linarith only [hr,hi]

lemma two_sites {r s t E : ℝ} (hr : (r-t)^2 ≤ E) (hs : (s-t)^2 ≤ E) :
    (r-s)^2 ≤ 4*E := by
  linarith only [hr,hs,sq_nonneg (r+s-2*t)]

lemma test_variation {r s t t' ρ σ W E F : ℝ} (hW : W ≤ 7000 * r^2)
    (ht : 0 ≤ t') (ht' : t' ≤ 2)
    (hr : (r-ρ)^2 ≤ E) (hs : (s-ρ)^2 ≤ E)
    (hu : (r*t-σ)^2 ≤ F) (hv : (s*t'-σ)^2 ≤ F) :
    W * (t-t')^2 ≤ 10^6 * (E+F) := by
  have hE := (sq_nonneg _).trans hr
  have hF := (sq_nonneg _).trans hu
  have h₁ := two_sites hu hv
  have h₂ := two_sites hs hr
  have h₃ : ((s-r)*t')^2 ≤ 16*E := by
    rw [mul_pow]
    exact (mul_le_mul h₂ (pow_le_pow_left₀ ht ht' 2)
      (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have h₄ : (r*(t-t'))^2 ≤ 8*F + 32*E := by
    have h : r*(t-t') = r*t-s*t' + (s-r)*t' := by ring
    rw [h]
    exact (sq_add _ _).trans (by linarith only [h₁,h₃])
  rw [mul_pow] at h₄
  linarith only [mul_le_mul_of_nonneg_right hW (sq_nonneg (t-t')),hE,hF,h₄]

end WeightedHilbert.Bearing.Polar
