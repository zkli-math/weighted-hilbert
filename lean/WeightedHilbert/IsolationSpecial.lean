import WeightedHilbert.BorderBasic
import WeightedHilbert.IsolationRoots
import WeightedHilbert.Sylvester

/-!
# Specializing the two polynomials of Appendix A

At a positive parameter the factor relating the bordered polynomial
to the residual determinant is positive. Thus the endpoint tests on
the residual supply all the sign changes required for root counting.
-/
noncomputable section
open Set Polynomial Matrix
namespace WeightedHilbert.Isolation
open Algebraic

/-- Identities of the bordered determinant used in isolation. -/
structure Specialization : Prop where
  degree : ∀ n x, (P_special n x).natDegree = n+1
  value : ∀ (n : ℕ) {t : ℝ}, 0 < t → ∀ x : ℝ,
    (P_special n (x:ℂ)).eval (t:ℂ) = ((n:ℂ)+1)*t*(residual n t x).det
  real : ∀ (n : ℕ) (t x : ℝ), ((P_special n (x:ℂ)).eval (t:ℂ)).im = 0

/-- Sign information required only on the two specified lists. -/
def SignTests : Prop :=
  ∀ n : ℕ, n = 42 ∨ n = 43 → ∀ s ∈ cells n, ∀ x ∈ band,
    (residual n ((s:ℝ)/1000) x).det.re *
      (residual n (((s:ℝ)+1)/1000) x).det.re < 0

def answerPolynomial : Polynomial ℚ := Polynomial.resultant (P 42) (P 43) 43 44

variable {n : ℕ} {x t : ℝ}

lemma Specialization.value_re (h : Specialization) (n : ℕ) (ht : 0 < t) (x : ℝ) :
    ((P_special n (x:ℂ)).eval (t:ℂ)).re =
      ((n:ℝ)+1)*t*(residual n t x).det.re := by
  rw [h.value n ht x]
  simp [Complex.mul_re,Complex.mul_im]

lemma Specialization.zero_iff (h : Specialization) (n : ℕ) (ht : 0 < t) (x : ℝ) :
    (P_special n (x:ℂ)).eval (t:ℂ) = 0 ↔ (residual n t x).det = 0 := by
  have hfac : ((n:ℂ)+1)*(t:ℂ) ≠ 0 := by
    have h' : ((n:ℝ)+1)*t ≠ 0 := by positivity
    simpa using Complex.ofReal_ne_zero.mpr h'
  rw [h.value n ht x,mul_eq_zero,or_iff_right hfac]

theorem Specialization.accounts (h : Specialization) (hs : SignTests)
    (hn : n = 42 ∨ n = 43) (hx : x ∈ band) :
    Accounts n (P_special n (x:ℂ)) := by
  apply Isolation.accounts hn (h.degree n x)
  intro s hm
  apply root_in_interval (fun t => h.real n t x)
  have hp := cells_pos hn hm
  have h1 : 0 < (s:ℝ)/1000 := by positivity
  have h2 : 0 < ((s:ℝ)+1)/1000 := by positivity
  rw [h.value_re n h1 x,h.value_re n h2 x,mul_mul_mul_comm]
  exact mul_neg_of_pos_of_neg (by positivity) (hs n hn s hm x hx)

theorem Specialization.resultant (h : Specialization) (x : ℝ) :
    aeval x answerPolynomial = 0 ↔
      ∃ z : ℂ, (P_special 42 (x:ℂ)).eval z = 0 ∧ (P_special 43 (x:ℂ)).eval z = 0 :=
  Sylvester.real_resultant_zero_iff x (P 42) (P 43)
    (h.degree 42 x) (h.degree 43 x) (by decide) (by decide)

/-- A singular residual gives a nonzero vector attaining the level.
It need not yet be a maximizing vector. -/
lemma level_le_curve (hn : 0 < n) (hd : (residual n t x).det = 0) :
    x ≤ curve n t := by
  obtain ⟨u,hu,hker⟩ := exists_mulVec_eq_zero_iff.mpr hd
  have hv := residual_value (a:=t) (μ:=x) u
  rw [hker,dotProduct_zero,eq_comm,Complex.ofReal_eq_zero] at hv
  exact (mul_le_mul_iff_left₀ (mass_sum_pos hu)).mp
    ((sub_eq_zero.mp hv).trans_le (modelBound_curve hn t u))

lemma Specialization.curve_root (h : Specialization) (hn : 0 < n)
    (ht : 0 < t) (he : curve n t = x) :
    (P_special n (x:ℂ)).eval (t:ℂ) = 0 := by
  rw [h.zero_iff n ht x,← he]
  exact exists_mulVec_eq_zero_iff.mp (curve_kernel hn t)

end WeightedHilbert.Isolation
