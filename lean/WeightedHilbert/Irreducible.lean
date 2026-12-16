import WeightedHilbert.ResultantDegree
import WeightedHilbert.Degree
import WeightedHilbert.Isolation
import WeightedHilbert.Algebraic

/-!
# Irreducibility of the resultant in Appendix A

The two active equations give a root. The real-root test excludes the
zero polynomial. The degree bound from the Sylvester formula now matches
the degree of that root proved with the finite-field witness.
-/
noncomputable section
namespace WeightedHilbert
open Polynomial Isolation

theorem resultant_associated :
    Associated (minpoly ℚ answer) answerPolynomial := by
  refine associated_of_dvd_of_natDegree_le (minpoly.dvd ℚ answer answer_zero)
    answerPolynomial_ne_zero ?_
  rw [answer_degree]
  exact answerPolynomial_degree_le

theorem resultant_irreducible :
    Irreducible (resultant (Algebraic.P 42) (Algebraic.P 43) 43 44) :=
  resultant_associated.irreducible (minpoly.irreducible algebraic_answer.isIntegral)

theorem resultant_degree : (resultant (Algebraic.P 42) (Algebraic.P 43) 43 44).natDegree = 1890 := by
  refine le_antisymm answerPolynomial_degree_le ?_
  rw [← answer_degree]
  exact natDegree_le_of_dvd (minpoly.dvd ℚ answer answer_zero) answerPolynomial_ne_zero

end WeightedHilbert
