import WeightedHilbert.BearingArgArc

/-!
# Contribution of a single factor

For a point b in the closed upper half-plane, the reflection difference
of log |w+b|² contributes the phase i times the conjugate of b/|b|.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators Classical
namespace WeightedHilbert.Bearing

namespace Argument
open Real

def pairLog (b : ℂ) (w : ℝ) : ℝ :=
  (log (Complex.normSq ((w:ℂ) + b)) - log (Complex.normSq ((-w:ℝ) + b))) / w

def direction (b : ℂ) : ℝ := arcsin (b.re / ‖b‖)

lemma direction_mem (b : ℂ) : direction b ∈ Icc (-(π/2)) (π/2) :=
  ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩

lemma sin_direction {b : ℂ} (hb : b ≠ 0) : sin (direction b) = b.re / ‖b‖ := by
  have hh : |b.re/‖b‖| ≤ 1 := by
    rw [abs_div,abs_of_pos (norm_pos_iff.mpr hb)]
    exact div_le_one_of_le₀ (Complex.abs_re_le_norm _) (norm_nonneg _)
  exact sin_arcsin (abs_le.mp hh).1 (abs_le.mp hh).2

lemma cos_direction {b : ℂ} (hb : b ≠ 0) (him : 0 ≤ b.im) :
    cos (direction b) = b.im / ‖b‖ := by
  have hn := norm_pos_iff.mpr hb
  rw [direction, cos_arcsin]
  have h : 1-(b.re/‖b‖)^2 = (b.im/‖b‖)^2 := by
    field_simp
    linarith [Complex.sq_norm_sub_sq_re b]
  rw [h,sqrt_sq (div_nonneg him hn.le)]

lemma cis_direction {b : ℂ} (hb : b ≠ 0) (him : 0 ≤ b.im) :
    cis (direction b) = Complex.I * conj (unit b) := by
  rw [cis,Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    cos_direction hb him, sin_direction hb, unit]
  apply Complex.ext <;> simp [neg_div, Complex.div_ofReal_re, Complex.div_ofReal_im]

lemma reflected_factor {b : ℂ} (hb : b ≠ 0) :
    pairLog b = spread ‖b‖ (-(direction b)) (direction b) := by
  funext w
  have hn := norm_pos_iff.mpr hb
  have hs : ‖b‖ * sin (direction b) = b.re := by
    rw [sin_direction hb,mul_div_cancel₀ _ hn.ne']
  have hp : Complex.normSq ((w:ℂ) + b) = radial ‖b‖ (-direction b) w := by
    rw [radial_eq,sin_neg,mul_neg,mul_assoc (2*w),hs,Complex.sq_norm]
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hq : Complex.normSq ((-w:ℝ) + b) = radial ‖b‖ (direction b) w := by
    rw [radial_eq,mul_assoc (2*w),hs,Complex.sq_norm]
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [pairLog,spread,hp,hq]

lemma pairLog_integral {b : ℂ} (hb : b ≠ 0) :
    Integrable (pairLog b) ∧ (∫ w, pairLog b w) = 4*π*direction b := by
  rw [reflected_factor hb]
  obtain ⟨ha,hc⟩ := direction_mem b
  have hn : -direction b ∈ Icc (-(π/2)) (π/2) := ⟨neg_le_neg hc, by linarith⟩
  obtain ⟨hi,he⟩ := spread_integral (norm_pos_iff.mpr hb) hn (direction_mem b)
  exact ⟨hi,he.trans (by ring)⟩

theorem pairLog_phase {b : ℂ} (hb : b ≠ 0) (him : 0 ≤ b.im) :
    cis ((∫ w, pairLog b w) / (4*π)) = Complex.I * conj (unit b) := by
  rw [(pairLog_integral hb).2, mul_div_cancel_left₀ _ (by positivity)]
  exact cis_direction hb him

end Argument

end WeightedHilbert.Bearing
