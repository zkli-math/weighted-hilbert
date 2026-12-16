import WeightedHilbert.IsolationBorder
import WeightedHilbert.AlgebraicSigns

/-!
# Appendix A. Isolation of the answer

The parameter polynomial at each real level in the stated closed
interval has only simple, real roots. The two lists of parameter
intervals overlap in exactly one interval. The common-root criterion
and the two curve comparisons there identify the answer uniquely.
-/
noncomputable section
open Set Polynomial
namespace WeightedHilbert
open Algebraic

namespace Isolation

theorem signTests : SignTests := by
  intro n hn s hs x hx
  exact signs hn hs hx

theorem parameter_roots {n : ℕ} (hn : n = 42 ∨ n = 43) {x : ℝ} (hx : x ∈ band) :
    Accounts n (P_special n (x:ℂ)) :=
  specialization.accounts signTests hn hx

theorem common_parameter {x : ℝ} (hx : x ∈ band) {z : ℂ}
    (h₁ : (P_special 42 (x:ℂ)).eval z = 0) (h₂ : (P_special 43 (x:ℂ)).eval z = 0) :
    ∃ t ∈ interval 964, (t:ℂ) = z ∧ curve 42 t = x ∧ curve 43 t = x :=
  specialization.common_level signTests hx h₁ h₂

theorem answerPolynomial_ne_zero : answerPolynomial ≠ 0 :=
  nonzero_of_signs signTests

end Isolation

/-- Proposition A.1, including both endpoints of the isolating interval. -/
theorem isolated_answer {x : ℝ}
    (hx : x ∈ Icc (31581133/10000000 : ℝ) (31581134/10000000)) :
    aeval x (Polynomial.resultant (P 42) (P 43) 43 44) = 0 ↔ x = answer :=
  Isolation.specialization.isolated Isolation.signTests hx

theorem answer_unique_root :
    ∃! x : ℝ, x ∈ Icc (31581133/10000000 : ℝ) (31581134/10000000) ∧
      aeval x (Polynomial.resultant (P 42) (P 43) 43 44) = 0 :=
  ⟨answer,⟨Isolation.answer_mem_band,Isolation.answer_zero⟩,
    fun _ h => (isolated_answer h.1).mp h.2⟩

end WeightedHilbert
