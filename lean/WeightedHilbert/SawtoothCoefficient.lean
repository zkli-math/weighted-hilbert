import WeightedHilbert.DirichletExpansion
import WeightedHilbert.Progression

/-! The Fourier coefficient calculation for the sawtooth in Section 1. -/
noncomputable section
open Real ComplexConjugate MeasureTheory Set
namespace WeightedHilbert
open Dirichlet
namespace Sawtooth

lemma coefficient {c : ℂ} (h : Complex.exp (c * ((2*π:ℝ):ℂ)) = 1) :
    (∫ t in (0:ℝ)..2*π, ((t-π:ℝ):ℂ) * Complex.exp (c*t)) = ((2*π:ℝ):ℂ)/c := by
  by_cases hc : c = 0
  · simp only [hc, zero_mul, Complex.exp_zero, mul_one, div_zero]
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_sub
      ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    push_cast
    ring
  have hu : ∀ x ∈ uIcc 0 (2*π),
      HasDerivAt (fun t : ℝ => ((t-π:ℝ):ℂ)) (1:ℂ) x := by
    intro x _
    simpa using ((hasDerivAt_id' x).sub_const π).ofReal_comp
  have hv : ∀ x ∈ uIcc 0 (2*π),
      HasDerivAt (fun t : ℝ => Complex.exp (c*t)/c) (Complex.exp (c*x)) x := by
    intro x _
    have hd := ((hasDerivAt_id' x).ofReal_comp.const_mul c).cexp.div_const c
    simpa only [Complex.ofReal_one,mul_one,mul_div_cancel_right₀ _ hc] using hd
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (continuous_const.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [one_mul, intervalIntegral.integral_div, integral_exp_mul_complex hc, h,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  push_cast
  ring

variable {n : ℕ}

lemma pair_period (i j : Fin n) :
    Complex.exp (frequency (grid n i) (grid n j) * ((2*π:ℝ):ℂ)) = 1 := by
  rw [← Complex.exp_int_mul_two_pi_mul_I ((j.val:ℤ)-i.val)]
  congr 1
  unfold frequency grid
  push_cast
  ring

lemma pair_coefficient (i j : Fin n) :
    (∫ t in (0:ℝ)..2*π,
        ((t-π:ℝ):ℂ) * Complex.exp (frequency (grid n i) (grid n j) * t)) =
      Complex.I * ((2*π:ℝ):ℂ) / ((grid n i-grid n j:ℝ):ℂ) := by
  rw [coefficient (pair_period i j)]
  by_cases h : i = j
  · simp [h,frequency]
  · exact div_frequency ((grid_strictMono n).injective.ne h) _

lemma rotate_period (u : Fin n → ℂ) : rotate (grid n) u (2*π) = u := by
  funext i
  rw [rotate]
  have he : Complex.I * ((2*π:ℝ):ℂ) * (grid n i:ℂ) = ↑(i.val+1:ℕ) * (2*π*Complex.I) := by
    unfold grid
    push_cast
    ring
  rw [he, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem orthogonality (u : Fin n → ℂ) :
    (∫ t in (0:ℝ)..2*π, energyAt (grid n) u t) = 2*π*∑ i, mass u i := by
  have h := mean_square (grid_strictMono n).injective u (2*π)
  rw [rotate_period,sub_self,sub_eq_zero] at h
  exact h

theorem saw_integral (u : Fin n → ℂ) :
    (∫ t in (0:ℝ)..2*π, (t-π) * energyAt (grid n) u t) = 2*π*H (grid n) u := by
  apply Complex.ofReal_injective
  rw [integral_expansion (grid n) u (2*π) (w := fun t => t-π) (by fun_prop),
    Complex.ofReal_mul, cForm_real, cForm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [pair_coefficient]
  ring

end Sawtooth
end WeightedHilbert
