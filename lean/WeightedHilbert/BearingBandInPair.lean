import WeightedHilbert.BearingBandInGeometry

/-!
# Comparing a pair of coefficients

Keep the factor two from the two orders of the pair. A free
parameter t in Young's inequality separates the squared error
of the fitted coefficients from their total weight.
-/
noncomputable section
open ComplexConjugate
namespace WeightedHilbert.Bearing.Band.Inside

def cross (z w : ℂ) := 2 * (conj z * w).im

lemma real_scale (z w : ℂ) (r s : ℝ) :
    cross (↑r*z) (↑s*w) = cross z w * (r*s) := by
  have he : conj (↑r*z) * (↑s*w) = (↑(r*s) : ℂ) * (conj z * w) := by
    rw [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  rw [cross,cross,he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma common_scale (z w c : ℂ) :
    cross (c*z) (c*w) = Complex.normSq c * cross z w := by
  have he : conj (c*z) * (c*w) = (↑(Complex.normSq c) : ℂ) * (conj z * w) := by
    rw [map_mul,Complex.normSq_eq_conj_mul_self]
    ring
  rw [cross,cross,he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma cross_le (z w : ℂ) : |cross z w| ≤ 2 * ‖z‖ * ‖w‖ := by
  rw [cross,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
  have h := Complex.abs_im_le_norm (conj z * w)
  rw [norm_mul,Complex.norm_conj] at h
  exact mul_le_mul_of_nonneg_left h (by norm_num)

lemma cross_two {z w : ℂ} {W : ℝ} (hz : ‖z‖^2 ≤ W) (hw : ‖w‖^2 ≤ W) :
    |cross z w| ≤ 2*W :=
  (cross_le _ _).trans (by linarith only [hz,hw,sq_nonneg (‖z‖-‖w‖)])

lemma young {r s W E t : ℝ} (ht : 0 < t) (hr : r^2 ≤ E) (hs : s^2 ≤ W) :
    2*r*s ≤ t*W + E/t := by
  rw [← sub_le_iff_le_add',le_div_iff₀ ht]
  linarith only [hr,mul_le_mul_of_nonneg_left hs (sq_nonneg t),sq_nonneg (r-t*s)]

lemma change_pair {z w y v : ℂ} {W E t : ℝ} (ht : 0 < t)
    (hw : ‖w‖^2 ≤ W) (hy : ‖y‖^2 ≤ W)
    (hz : ‖z-y‖^2 ≤ E) (hv : ‖w-v‖^2 ≤ E) :
    |cross z w - cross y v| ≤ 2 * (t*W + E/t) := by
  have he : cross z w - cross y v = cross (z-y) w + cross y (w-v) := by
    simp only [cross,map_sub,sub_mul,mul_sub,Complex.sub_im]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (cross_le _ _) (cross_le _ _)).trans ?_)
  linarith only [young ht hz hw,young ht hv hy]

lemma change_factor {P Q d g t W E ε : ℝ}
    (hd : 0 ≤ d ∧ d ≤ 1) (he : |d-g| ≤ 10^6*ε)
    (hQ : |Q| ≤ 2*W) (hPQ : |P-Q| ≤ 2 * (t*W + E/t)) :
    |P*d-Q*g| ≤ 2 * (t*W + E/t) + 2 * 10^6 * (ε*W) := by
  have hw := (abs_nonneg _).trans hQ
  rw [show P*d-Q*g = (P-Q)*d + Q*(d-g) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg hd.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hd.2).trans hPQ
  rw [abs_mul]
  exact (mul_le_mul hQ he (abs_nonneg _) hw).trans_eq (by ring)

end WeightedHilbert.Bearing.Band.Inside
