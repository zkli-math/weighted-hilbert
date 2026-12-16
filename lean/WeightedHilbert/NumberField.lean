import WeightedHilbert.ParameterDegree
import WeightedHilbert.ParameterField

/-!
# The level and the parameter generate the same number field

Each generates a field of degree 1890. Since every conjugate of the
parameter over the field of the level is equal to the parameter itself,
the inclusion of these two fields is an equality.
-/
noncomputable section
namespace WeightedHilbert
open IntermediateField

theorem crossing_fields {a : ℝ} (h : Crossing a answer) : ℚ⟮a⟯ = ℚ⟮answer⟯ := by
  haveI := adjoin.finiteDimensional algebraic_answer.isIntegral
  refine eq_of_le_of_finrank_eq (adjoin_simple_le_iff.mpr h.parameter_mem_field) ?_
  rw [adjoin.finrank h.algebraic.1.isIntegral, adjoin.finrank algebraic_answer.isIntegral,
    parameter_degree h,answer_degree]

end WeightedHilbert
