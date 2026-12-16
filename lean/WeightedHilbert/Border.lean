import WeightedHilbert.BorderDerivative

/-!
# The polynomial identity in Appendix A

Specializing t first gives a level polynomial over ℂ. The Schur
complement applies away from finitely many levels. Polynomial identity
extends the result over the singular levels. Injectivity of simultaneous
specialization recovers the identity in ℚ[X][t].
-/
noncomputable section
namespace WeightedHilbert.Algebraic
open Matrix Polynomial

/-- Formal differentiation in the inner variable X. -/
def partialLevel (p : Bi) : Bi :=
  p.sum (fun i a => monomial i (derivative a))

theorem partialLevel_coeff (p : Bi) (i : ℕ) :
    (partialLevel p).coeff i = derivative (p.coeff i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have ha : partialLevel (p+q) = partialLevel p + partialLevel q :=
      sum_add_index p q _ (fun _ => by simp) (fun _ _ _ => by simp)
    rw [ha, coeff_add, coeff_add, hp, hq, map_add]
  | monomial k a =>
    rw [partialLevel, sum_monomial_index _ _ (by simp), coeff_monomial, coeff_monomial]
    split_ifs <;> simp

def fixParameter (t : ℂ) : Bi →+* Polynomial ℂ :=
  eval₂RingHom (mapRingHom (algebraMap ℚ ℂ)) (C t)

lemma fixParameter_monomial (t : ℂ) (k : ℕ) (a : Polynomial ℚ) :
    fixParameter t (monomial k a) = a.map (algebraMap ℚ ℂ) * C (t^k) := by
  rw [fixParameter, coe_eval₂RingHom, eval₂_monomial, coe_mapRingHom, map_pow]

lemma fixParameter_eval (t x : ℂ) (p : Bi) :
    (fixParameter t p).eval x = biEval t x p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval_add, hp, hq, map_add]
  | monomial k a =>
    rw [fixParameter_monomial, eval_mul, eval_C, eval_map, biEval,
      coe_eval₂RingHom, eval₂_monomial, coe_eval₂RingHom]

lemma fixParameter_partialLevel (t : ℂ) (p : Bi) :
    fixParameter t (partialLevel p) = derivative (fixParameter t p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have ha : partialLevel (p+q) = partialLevel p + partialLevel q :=
      sum_add_index p q _ (fun _ => by simp) (fun _ _ _ => by simp)
    rw [ha, map_add, map_add, hp, hq, map_add]
  | monomial k a =>
    rw [partialLevel, sum_monomial_index _ _ (by simp), fixParameter_monomial,
      fixParameter_monomial, derivative_mul, derivative_map, derivative_C, mul_zero, add_zero]

lemma fixParameter_ext {p q : Bi} (h : ∀ t, fixParameter t p = fixParameter t q) : p = q := by
  apply Polynomial.ext
  intro i
  apply level_ext
  intro x
  have he : p.map (eval₂RingHom (algebraMap ℚ ℂ) x) =
      q.map (eval₂RingHom (algebraMap ℚ ℂ) x) := by
    apply Polynomial.funext
    intro t
    rw [biEval_eq, biEval_eq, ← fixParameter_eval, ← fixParameter_eval, h]
  rw [← coeff_map, ← coeff_map, he]

theorem D_level (n : ℕ) (t : ℂ) :
    fixParameter t (D n) = (levelCore n t).det := by
  apply Polynomial.funext
  intro x
  rw [fixParameter_eval, ← biEval_eq, ← coe_evalRingHom x, RingHom.map_det, levelCore_eval]
  exact D_special_eval n t x

theorem P_level (n : ℕ) (t : ℂ) :
    fixParameter t (P n) =
      C (((n : ℂ)+1)*t) * fixParameter t (D n) - derivative (fixParameter t (D n)) := by
  rw [D_level]
  apply Polynomial.eq_of_infinite_eval_eq
  refine (finite_setOf_isRoot (levelCore_det_ne n t)).infinite_compl.mono ?_
  intro x hx
  change (levelCore n t).det.eval x ≠ 0 at hx
  rw [← coe_evalRingHom x, RingHom.map_det, levelCore_eval] at hx
  change (fixParameter t (P n)).eval x = _
  rw [fixParameter_eval, ← biEval_eq, eval_sub, eval_mul, eval_C, derivative_levelCore_eval,
    ← coe_evalRingHom x, RingHom.map_det, levelCore_eval]
  exact (P_special_eval n t x).trans (border_nonsingular_core n t x hx)

/-- This includes every singular level and the degenerate parameter t = 0. -/
theorem border_derivative (n : ℕ) (t x : ℂ) :
    (border n t x).det =
      ((n : ℂ)+1)*t * (core n t x).det - (core n t x).adjugate.trace := by
  have he := congrArg (eval x) (P_level n t)
  rw [fixParameter_eval, ← biEval_eq, eval_sub, eval_mul, eval_C, D_level,
    derivative_levelCore_eval, ← coe_evalRingHom x, RingHom.map_det, levelCore_eval] at he
  exact (P_special_eval n t x).symm.trans he

/-- The defining identity of the rational bivariate polynomial in the paper. -/
theorem P_eq (n : ℕ) :
    P n = C (C ((n : ℚ)+1)) * X * D n - partialLevel (D n) := by
  apply fixParameter_ext
  intro t
  rw [P_level, map_sub, map_mul, map_mul, fixParameter_partialLevel]
  have ht : fixParameter t X = C t := eval₂_X _ _
  have hc : fixParameter t (C (C ((n : ℚ)+1))) = C ((n : ℂ)+1) := by
    rw [fixParameter, coe_eval₂RingHom, eval₂_C, coe_mapRingHom, map_C]
    simp
  rw [map_mul, ht, hc]

end WeightedHilbert.Algebraic
