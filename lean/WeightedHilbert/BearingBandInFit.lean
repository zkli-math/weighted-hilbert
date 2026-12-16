import WeightedHilbert.BearingBandInPair

/-!
# The fitted progression

Normalize each coefficient by the square root of its spacing.
The fitted coefficients are the model vector times one complex
number. The squared norm of that multiplier is the block weight
divided by the model weight, also when the block has zero weight.
-/
noncomputable section
open Finset
namespace WeightedHilbert.Bearing.Band.Inside
open Profile

variable {n : ℕ} {x b : Fin n → ℝ} {B : Block b} {u : Fin n → ℂ} {a μ : ℝ} {γ : ℂ}

def scaled (b : Fin n → ℝ) (u : Fin n → ℂ) (i : Fin n) : ℂ :=
  u i / (↑(√(b i)) : ℂ)

def multiplier (u : Fin n → ℂ) (a : ℝ) (B : Block b) (γ : ℂ) : ℂ :=
  γ * (↑(rms (B.weights u) (B.model a)) : ℂ)

def fit (u : Fin n → ℂ) (a : ℝ) (B : Block b) (γ : ℂ) (i : Fin B.len) :=
  multiplier u a B γ * target a i

lemma scaled_eq (hb : ∀ i, 0 < b i) (u : Fin n → ℂ) (i : Fin n) :
    (↑(√(b i)) : ℂ) * scaled b u i = u i :=
  mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hb i)).ne')

lemma cross_eq (hb : ∀ i, 0 < b i) (x : Fin n → ℝ) (u : Fin n → ℂ) (i j : Fin n) :
    cross (u i) (u j) / (x j-x i) =
      cross (scaled b u i) (scaled b u j) * factor x b i j := by
  rw [factor,← mul_div_assoc,← real_scale,scaled_eq hb,scaled_eq hb]

lemma scaled_sq (hb : ∀ i, 0 < b i) (u : Fin n → ℂ) (i : Fin B.len) :
    ‖scaled b u (B.site i)‖^2 = B.weights u i := by
  rw [scaled,Complex.sq_norm,Complex.normSq_div,Complex.normSq_ofReal,
    Real.mul_self_sqrt (hb _).le]
  rfl

lemma scaled_le (hb : ∀ i, 0 < b i) (u : Fin n → ℂ) (i : Fin B.len) :
    ‖scaled b u (B.site i)‖^2 ≤ weightB u B := by
  rw [scaled_sq (B := B) hb u i]
  exact single_le_sum (f := B.weights u) (fun _ _ => size_nonneg hb u _) (mem_univ i)

lemma fit_target_sq (B : Block b) (a : ℝ) (i : Fin B.len) :
    Complex.normSq (target a i) = B.model a i := by
  rw [Complex.normSq_eq_norm_sq,target,norm_mul,Polar.cis_norm,mul_one,Polar.model_sq B]

lemma fit_error (u : Fin n → ℂ) (a : ℝ) (γ : ℂ) (i : Fin B.len) :
    ‖scaled b u (B.site i) - fit u a B γ i‖^2 ≤ blockError u a B γ :=
  single_le_sum (f := fun j => ‖scaled b u (B.site j) - fit u a B γ j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

lemma multiplier_sq (h : Polar.Setup x b a μ) (u : Fin n → ℂ) (B : Block b) (hγ : ‖γ‖ = 1) :
    Complex.normSq (multiplier u a B γ) = weightB u B / Mixture.total B.len a := by
  have ht := Mixture.total_pos B.active h.crossing.test
  rw [multiplier,Complex.normSq_mul,Complex.normSq_eq_norm_sq,hγ,one_pow,one_mul,
    Complex.normSq_ofReal,← sq,rms]
  exact Real.sq_sqrt (div_nonneg (h.weight_nn u B) ht.le)

lemma fit_sum (h : Polar.Setup x b a μ) (u : Fin n → ℂ) (B : Block b) (hγ : ‖γ‖ = 1) :
    (∑ i, ‖fit u a B γ i‖^2) = weightB u B := by
  have ht := Mixture.total_pos B.active h.crossing.test
  simp only [fit,Complex.sq_norm,Complex.normSq_mul,multiplier_sq h u B hγ,
    fit_target_sq B a,← mul_sum]
  exact div_mul_cancel₀ _ ht.ne'

lemma fit_le (h : Polar.Setup x b a μ) (u : Fin n → ℂ) (hγ : ‖γ‖ = 1) (i : Fin B.len) :
    ‖fit u a B γ i‖^2 ≤ weightB u B := by
  exact (single_le_sum (f := fun j => ‖fit u a B γ j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq (fit_sum h u B hγ)

lemma fit_cross (h : Polar.Setup x b a μ) (u : Fin n → ℂ) (hγ : ‖γ‖ = 1)
    (i j : Fin B.len) :
    cross (fit u a B γ i) (fit u a B γ j) * (1 / (grid B.len j-grid B.len i)) =
      (weightB u B / Mixture.total B.len a) *
      (cross (target a i) (target a j) / (grid B.len j-grid B.len i)) := by
  rw [fit,fit,common_scale,multiplier_sq h u B hγ]
  ring

end WeightedHilbert.Bearing.Band.Inside
