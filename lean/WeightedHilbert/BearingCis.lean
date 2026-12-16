import WeightedHilbert.BearingPair
import WeightedHilbert.BearingScalarProfile
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The logarithmic correction to the two model vectors

The estimates are invariant under multiplying the entire vector by a
constant of modulus one. We compare adjacent phases after the same
rotation by i on each side.
-/
noncomputable section
open ComplexConjugate MeasureTheory
namespace WeightedHilbert.Bearing

lemma cis_mul (s t : ℝ) : cis (s+t) = cis s * cis t := by
  simp only [cis,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma cis_neg (t : ℝ) : cis (-t) = conj (cis t) := by
  rw [cis,cis,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    Complex.ofReal_neg,neg_mul,mul_neg]

lemma cis_norm (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

def circle (t : ℝ) := cis (t / (2*Real.pi))

lemma circle_norm (t : ℝ) : ‖circle t‖ = 1 := cis_norm _

lemma circle_chord (s t : ℝ) : ‖circle s - circle t‖ ≤ |s-t| := by
  have hf : circle s - circle t = (circle (s-t)-1)*circle t := by
    rw [sub_mul,one_mul,circle,circle,circle,← cis_mul,← add_div,sub_add_cancel]
  rw [hf,norm_mul,circle_norm,mul_one]
  let z : ℂ := (↑((s-t)/(2*Real.pi)) : ℂ) * Complex.I
  have hz : ‖z‖ = |s-t| / (2*Real.pi) := by
    unfold z
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0:ℝ)< 2*Real.pi)]
  by_cases h : ‖z‖ ≤ 1
  · refine (Complex.norm_exp_sub_one_le h).trans ?_
    rw [hz,← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ)<2*Real.pi)]
    nlinarith [Real.pi_gt_three,abs_nonneg (s-t)]
  · refine (norm_sub_le _ _).trans ?_
    rw [circle_norm,norm_one]
    rw [hz,not_le,lt_div_iff₀ (by positivity : (0:ℝ)<2*Real.pi)] at h
    linarith [Real.pi_gt_three]

lemma circle_crude (s t : ℝ) : ‖circle s - circle t‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by rw [circle_norm,circle_norm]; norm_num)

variable {a μ : ℝ} {k : ℕ}

def adjusted (a : ℝ) (i j : Fin k) :=
  reference a i j + 2*Real.pi * (shift a i - shift a j)

lemma model_nz (hc : Crossing a μ) (h : k = 42 ∨ k = 43) (i : Fin k) :
    Mixture.vector k a i ≠ 0 := by
  intro hz
  have hp := profile_pos hc h i
  simp only [mass,hz,map_zero,lt_self_iff_false] at hp

theorem adjusted_identity (law : ArgumentLaw) (hc : Crossing a μ) (h : k = 42 ∨ k = 43)
    (i j : Fin k) (hi : i.val+1 = j.val) :
    circle (adjusted a i j) = Complex.I * modelUnit a i * conj (modelUnit a j) := by
  have hlt : i < j := by omega
  have he := (law (Regular.grid_order k).injective zero_le_one (profile_max hc h)
    (Regular.grid_order k hlt) (model_nz hc h i) (model_nz hc h j)).2
  rw [circle, adjusted, add_div, mul_div_cancel_left₀ _ (by positivity : (2*Real.pi) ≠ 0),
    cis_mul, reference, he, sub_eq_add_neg,cis_mul,cis_neg,modelUnit,modelUnit,map_mul]
  ring

/-- Turn the one-parameter estimate for the logarithms into a bound
for the chord on the unit circle. -/
lemma angle_loss {W E s t : ℝ} (hw : 0 ≤ W)
    (h : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → r*W*|s-t| ≤ 4000*E + 4*r^2*W) :
    W * ‖circle s-circle t‖^2 ≤ 64000*E := by
  let d := ‖circle s-circle t‖
  have h₀ : 0 ≤ d := norm_nonneg _
  have he := h (d/8) (by positivity) (by have : d ≤ 2 := circle_crude s t; linarith)
  have ht := mul_le_mul_of_nonneg_left (circle_chord s t) (by positivity : 0 ≤ d/8*W)
  change W*d^2 ≤ _
  linarith only [ht.trans he]

end WeightedHilbert.Bearing
