import WeightedHilbert.BorderDegree
import WeightedHilbert.IsolationCurve

/-!
# The actual resultant and the crossing

The specialization identities follow from the bordered matrix.
The vanishing at the answer uses only the two maximizing vectors.
-/
noncomputable section
open Polynomial
namespace WeightedHilbert.Isolation
open Algebraic

theorem specialization : Specialization :=
  ⟨P_special_natDegree,fun n _ ht x => P_special_residual n ht x,P_special_real⟩

theorem answer_zero : aeval answer answerPolynomial = 0 :=
  specialization.answer_zero

theorem nonzero_of_signs (hs : SignTests) : answerPolynomial ≠ 0 := by
  intro hp
  have hx : (31581133/10000000 : ℝ) ∈ band := by norm_num [band]
  have he := (specialization.isolated hs hx).mp (by rw [hp,map_zero])
  linarith only [he,answer_decimal.1]

end WeightedHilbert.Isolation
