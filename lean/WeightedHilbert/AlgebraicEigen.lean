import Mathlib.Analysis.Matrix.Order
import WeightedHilbert.Curve

/-!
# Attained curves and the corresponding eigenvalue equations

The quadratic form of the Hermitian residual is exactly the difference
between the proposed bound and the homogeneous model. A maximizing
unit vector therefore lies in the kernel of the residual.
-/
noncomputable section
open ComplexConjugate Matrix
open scoped ComplexOrder
namespace WeightedHilbert.Algebraic

def entry (n : ℕ) (i j : Fin n) : ℂ :=
  Complex.I / ((grid n i - grid n j : ℝ) : ℂ)

def residual (n : ℕ) (a μ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal (fun i => (μ:ℂ) - a * (endWeight n i : ℂ)) -
  Matrix.of (entry n) -
  Matrix.of (fun _ _ => (1:ℂ) / (a*((n:ℂ)+1)))

variable {n : ℕ} {a μ : ℝ}

lemma entry_star (i j : Fin n) : star (entry n j i) = entry n i j := by
  rw [entry, entry, Complex.star_def, map_div₀, Complex.conj_I, Complex.conj_ofReal,
    ← neg_sub (grid n i), Complex.ofReal_neg, neg_div_neg_eq]

lemma residual_hermitian (n : ℕ) (a μ : ℝ) : (residual n a μ).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  rw [residual, sub_apply, sub_apply, sub_apply, sub_apply, of_apply, of_apply,
    of_apply, of_apply, star_sub, star_sub, entry_star, diagonal_apply, diagonal_apply]
  by_cases h : i = j
  · subst j
    simp
  · simp [h,Ne.symm h]

lemma residual_apply (u : Fin n → ℂ) (i : Fin n) :
    (residual n a μ *ᵥ u) i =
      ((μ:ℂ)-a*(endWeight n i:ℂ)) * u i - (∑ j, entry n i j * u j) -
      (∑ j, u j) / (a*((n:ℂ)+1)) := by
  rw [residual, sub_mulVec, sub_mulVec, Pi.sub_apply, Pi.sub_apply, mulVec_diagonal]
  simp only [mulVec, dotProduct, Matrix.of_apply, ← Finset.mul_sum, div_eq_mul_inv]
  ring

lemma mass_term (u : Fin n → ℂ) (i : Fin n) :
    conj (u i) * (((μ:ℂ)-a*(endWeight n i:ℂ)) * u i) =
      ((μ * mass u i - a * (endWeight n i * mass u i) : ℝ):ℂ) := by
  simp only [mass,Complex.ofReal_sub, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
  ring

lemma cross_term (u : Fin n → ℂ) :
    ∑ i, conj (u i) * (∑ j, entry n i j * u j) = (H (grid n) u : ℂ) := by
  rw [cForm_real, cForm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold entry
  ring

lemma residual_value (u : Fin n → ℂ) :
    star u ⬝ᵥ residual n a μ *ᵥ u = ((μ * (∑ i, mass u i) - model n a u : ℝ):ℂ) := by
  rw [dotProduct]
  simp only [Pi.star_apply, Complex.star_def, residual_apply, mul_sub, mass_term,
    Finset.sum_sub_distrib, cross_term, ← Finset.sum_mul, ← map_sum,
    ← Complex.ofReal_sum]
  rw [← Finset.mul_sum, ← Finset.mul_sum, model, diag]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_one, Complex.normSq_eq_conj_mul_self]
  ring

lemma residual_psd (h : ModelBound n a μ) : (residual n a μ).PosSemidef := by
  refine ⟨residual_hermitian _ _ _, fun u => ?_⟩
  rw [residual_value, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨sub_nonneg.mpr (h u),rfl⟩

theorem curve_kernel (hn : 0 < n) (a : ℝ) :
    ∃ u : Fin n → ℂ, u ≠ 0 ∧ residual n a (curve n a) *ᵥ u = 0 := by
  obtain ⟨u,hu,he,_⟩ := curve_attained hn a
  change ∑ i, mass u i = 1 at hu
  refine ⟨u, fun h => by simp [h] at hu, ?_⟩
  rw [← (residual_psd (modelBound_curve hn a)).dotProduct_mulVec_zero_iff, residual_value,
    hu, mul_one, he, sub_self, Complex.ofReal_zero]

end WeightedHilbert.Algebraic
