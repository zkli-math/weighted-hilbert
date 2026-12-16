import WeightedHilbert.BorderCommutator

/-!
# No zero sum at a maximum

A diagonal perturbation of the Hilbert array cannot have a nonzero
eigenvector with zero sum. This also applies to the model with its
additional square of a sum, since that term vanishes on such a vector.
This argument uses no numerical comparison.
-/

noncomputable section
namespace WeightedHilbert.Algebraic
open Matrix
open scoped ComplexOrder
variable {n : ℕ} {a μ : ℝ} {u : Fin n → ℂ}

theorem core_hermitian (n : ℕ) (t x : ℝ) : (core n t x).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [core, sub_apply, of_apply, star_sub, entry_star, diagonal_apply]
  by_cases e : i = j
  · subst j
    simp
  · simp [e, Ne.symm e]

theorem core_sum_ne (hu : u ≠ 0) (he : core n a μ *ᵥ u = 0) :
    (∑ i, u i) ≠ 0 := by
  intro hz
  have hl : star u ᵥ* core n a μ = 0 := by
    have hs := star_mulVec (core n a μ) u
    rw [he, star_zero, (core_hermitian n a μ).eq] at hs
    exact hs.symm
  have ho : ones n *ᵥ u = 0 := by
    funext i
    simp [ones,mulVec,dotProduct,hz]
  have hc := congrArg (fun A => star u ⬝ᵥ A *ᵥ u) (core_commutator n a μ)
  simp only [sub_mulVec,← mulVec_mulVec,he,mulVec_zero,zero_sub,dotProduct_neg,
    dotProduct_mulVec,hl,zero_vecMul,zero_dotProduct,neg_zero,smul_mulVec,ho,one_mulVec,
    dotProduct_smul,smul_eq_mul,neg_mul,mul_neg,neg_neg] at hc
  exact hu (dotProduct_star_self_eq_zero.mp ((mul_eq_zero.mp hc.symm).resolve_left
    Complex.I_ne_zero))

theorem residual_sum_ne (hu : u ≠ 0) (he : residual n a μ *ᵥ u = 0) :
    (∑ i, u i) ≠ 0 := by
  intro hz
  have h : core n a μ *ᵥ u = 0 := by
    rw [residual,sub_mulVec] at he
    have h0 : (Matrix.of fun _ _ : Fin n => (1:ℂ) / (a * ((n:ℂ)+1))) *ᵥ u = 0 := by
      funext i
      simp only [mulVec,dotProduct,of_apply,← Finset.mul_sum,hz,mul_zero,Pi.zero_apply]
    rw [h0,sub_zero] at he
    exact he
  exact (core_sum_ne hu h) hz

theorem maximizing_sum_ne (hn : 0 < n) (hv : ∑ i, mass u i = 1)
    (he : model n a u = curve n a) : (∑ i, u i) ≠ 0 := by
  apply residual_sum_ne (a := a) (μ := curve n a) (by intro hz; simp [hz] at hv)
  rw [← (residual_psd (modelBound_curve hn a)).dotProduct_mulVec_zero_iff,
    residual_value,hv,he,mul_one,sub_self,Complex.ofReal_zero]

end WeightedHilbert.Algebraic
