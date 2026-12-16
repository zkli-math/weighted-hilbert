import WeightedHilbert.DegreeChecks
import WeightedHilbert.DegreePrime
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Algebraic degree of the answer

This proof uses the two active curves. It does not use the analytic
upper bound, the two long computations or the root isolation argument.
-/
noncomputable section
namespace WeightedHilbert.Degree
open Polynomial Seed Radix

lemma one_polynomial : polynomial 1890 1 = 1 := by
  have ht : ∀ j, 1890 ≤ j → (1:ℕ[X]).coeff j = 0 := by
    intro j hj
    exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_one]; omega)
  have hb : ∀ j, (1:ℕ[X]).coeff j < B := by
    intro j
    rw [coeff_one]
    split_ifs <;> decide
  simpa using recover ht hb

lemma level_large {F : Type} [Field F] [Algebra (ZMod p) F]
    {y : F} (hy : y^1890 = (c:F)) :
    LargeDegree (ZMod p) (aeval y (polynomial 1890 level)) 1890 := by
  have hne : y ≠ 0 := by
    have hc := (map_ne_zero_iff (algebraMap (ZMod p) F)
      (algebraMap (ZMod p) F).injective).mpr c_ne_zero
    rw [map_natCast,← hy] at hc
    exact fun he => hc (by rw [he,zero_pow (by decide)])
  let f := (polynomial 1890 level).map (algebraMap ℕ (ZMod p))
  have hl : f.coeff 1 ≠ 0 := by
    unfold f
    rw [coeff_map,polynomial_coeff, if_pos (by decide),level_linear]
    decide +kernel
  have hd : f.natDegree ≤ 1889 := by
    refine natDegree_map_le.trans ?_
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [polynomial_coeff, if_neg (by omega)]
  rw [← aeval_map_algebraMap (ZMod p)]
  exact degree_scaled (action hy) distinct hne (Nat.lt_succ_of_le hd) hl

theorem modular (F : Type) [Field F] [Algebra (ZMod p) F] [CharP F p]
    {y : F} (hy : y^1890 = (c:F)) : (minpoly ℚ answer).natDegree = 1890 := by
  have h₁ := checked_block hy (by decide : 0 < p) (by decide) (by decide)
    (by simp [Nodes] : Fintype.card (Nodes 42) ≤ 44) (by decide)
    level_ok parameter_ok u_ok u_solves
  have h₂ := checked_block hy (by decide : 0 < p) (by decide) (by decide)
    (by simp [Nodes] : Fintype.card (Nodes 43) ≤ 44) (by decide)
    level_ok parameter_ok v_ok v_solves
  refine degree_from_witness (by decide) diagonals imaginary imaginary_sq ?_ ?_ h₁ h₂
    (level_large hy)
  · intro he
    have hn := congrFun he none
    simp [u,one_polynomial] at hn
  · intro he
    have hn := congrFun he none
    simp [v,one_polynomial] at hn

end WeightedHilbert.Degree

namespace WeightedHilbert
open Degree.Seed

/-- The degree of the minimal polynomial over the rationals. -/
theorem answer_degree : (minpoly ℚ answer).natDegree = 1890 := by
  let F := AlgebraicClosure (ZMod p)
  letI : CharP F p := charP_of_injective_algebraMap' (ZMod p) F p
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (c:F) (by decide : 0 < 1890)
  exact Degree.modular F hy

end WeightedHilbert
