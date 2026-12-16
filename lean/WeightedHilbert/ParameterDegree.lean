import WeightedHilbert.ParameterPencil
import WeightedHilbert.Degree
import WeightedHilbert.Algebraic

/-!
# The parameter also has degree 1890

The same modular witnesses as in the proof for the level work for
the parameter. The stored integer polynomial encodes its negative,
after multiplication by 43 · 44 · 42!.
-/
noncomputable section
namespace WeightedHilbert.Degree
open Polynomial Seed Radix

lemma parameter_linear : digit parameter 1 = 1188132 := by decide +kernel

lemma parameter_large {F : Type} [Field F] [Algebra (ZMod p) F]
    {y : F} (hy : y^1890 = (c:F)) :
    LargeDegree (ZMod p) (-aeval y (polynomial 1890 parameter)) 1890 := by
  have hne : y ≠ 0 := by
    have hc := (map_ne_zero_iff (algebraMap (ZMod p) F)
      (algebraMap (ZMod p) F).injective).mpr c_ne_zero
    rw [map_natCast,← hy] at hc
    exact fun he => hc (by rw [he,zero_pow (by decide)])
  let f := (polynomial 1890 parameter).map (algebraMap ℕ (ZMod p))
  have hl : (-f).coeff 1 ≠ 0 := by
    unfold f
    rw [coeff_neg, neg_ne_zero, coeff_map, polynomial_coeff, if_pos (by decide), parameter_linear]
    decide +kernel
  have hd : (-f).natDegree ≤ 1889 := by
    rw [natDegree_neg]
    refine natDegree_map_le.trans ?_
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [polynomial_coeff, if_neg (by omega)]
  rw [← aeval_map_algebraMap (ZMod p), ← map_neg]
  exact degree_scaled (action hy) distinct hne (Nat.lt_succ_of_le hd) hl

def rescale : ℤ := 44*fac*43

lemma rescale_ne : rescale ≠ 0 := by decide +kernel

lemma parameter_real {a : ℝ} (h : Crossing a answer) :
    eval₂ (atI Complex.I Complex.I_sq) (((rescale:ℝ)*a:ℝ):ℂ) parameterEquation = 0 := by
  obtain ⟨u,hu,h₁⟩ := block_at_curve (by decide) (by decide) h.pos h.left 44
  obtain ⟨v,hv,h₂⟩ := block_at_curve (by decide) (by decide) h.pos h.right 43
  have ht : (((rescale:ℝ)*a:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (Int.cast_ne_zero.mpr rescale_ne) h.pos.ne')
  refine parameter_zero Complex.I_sq ht hu hv (z := (answer:ℂ)) ?_ ?_
  · convert h₁ using 1
    unfold rescale
    push_cast
    ring
  · convert h₂ using 1
    unfold rescale
    push_cast
    ring

theorem parameter_modular {a : ℝ} (ha : Crossing a answer)
    (F : Type) [Field F] [Algebra (ZMod p) F] [CharP F p]
    {y : F} (hy : y^1890 = (c:F)) :
    (minpoly ℚ ((rescale:ℝ)*a)).natDegree = 1890 := by
  have h₁ := checked_block hy (by decide : 0 < p) (by decide) (by decide)
    (by simp [Nodes] : Fintype.card (Nodes 42) ≤ 44) (by decide)
    level_ok parameter_ok u_ok u_solves
  have h₂ := checked_block hy (by decide : 0 < p) (by decide) (by decide)
    (by simp [Nodes] : Fintype.card (Nodes 43) ≤ 44) (by decide)
    level_ok parameter_ok v_ok v_solves
  have hl := parameter_large hy
  have hT : -aeval y (polynomial 1890 parameter) ≠ 0 := by
    intro hz
    have he := hl X X_ne_zero (by rw [aeval_X]; exact hz)
    rw [natDegree_X] at he
    omega
  refine degree_of_modular_root hl (by decide)
    (combine imaginary parameterEquation) (combine_real (parameter_real ha) _)
    ((combine_le _ _).trans parameter_coeff.1) ?_ ?_
  · rw [map_combine _ _ imaginary_sq]
    exact parameter_reduction (by decide : 0 < p) diagonals imaginary_sq
  · have hF : (imaginary:F)^2 = -1 := by
      have hh := congrArg (algebraMap (ZMod p) F) imaginary_sq
      simpa using hh
    have hh : (algebraMap (ZMod p) F).comp (atI (imaginary:ZMod p) imaginary_sq) =
        atI (imaginary:F) hF := by
      ext z
      simp [atI]
    rw [map_combine _ _ imaginary_sq, aeval_def, eval₂_map, hh]
    refine parameter_zero hF hT ?_ ?_ h₁ h₂
    · intro he
      have hn := congrFun he none
      simp [u,one_polynomial] at hn
    · intro he
      have hn := congrFun he none
      simp [v,one_polynomial] at hn

open IntermediateField

lemma scaled_field {a : ℝ} :
    ℚ⟮(rescale:ℝ)*a⟯ = ℚ⟮a⟯ := by
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr (mul_mem (intCast_mem _ _) (mem_adjoin_simple_self ℚ a))
  · refine adjoin_simple_le_iff.mpr ?_
    have hn : (rescale:ℝ) ≠ 0 := Int.cast_ne_zero.mpr rescale_ne
    simpa only [mul_div_cancel_left₀ _ hn] using
      (div_mem (mem_adjoin_simple_self ℚ ((rescale:ℝ)*a))
        (intCast_mem ℚ⟮(rescale:ℝ)*a⟯ rescale))

end WeightedHilbert.Degree

namespace WeightedHilbert
open Degree Degree.Seed IntermediateField

theorem parameter_degree {a : ℝ} (h : Crossing a answer) :
    (minpoly ℚ a).natDegree = 1890 := by
  let F := AlgebraicClosure (ZMod p)
  letI : CharP F p := charP_of_injective_algebraMap' (ZMod p) F p
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (c:F) (by decide : 0 < 1890)
  have hd := parameter_modular h F hy
  have hs : IsIntegral ℚ (rescale:ℝ) := by
    simpa using (isIntegral_algebraMap (R := ℚ) (A := ℝ) (x := (rescale:ℚ)))
  rw [← adjoin.finrank (hs.mul h.algebraic.1.isIntegral),scaled_field,
    adjoin.finrank h.algebraic.1.isIntegral] at hd
  exact hd

end WeightedHilbert
