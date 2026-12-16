import WeightedHilbert.BorderDegree

/-!
# The commutator and the adjugate in Appendix A

For this particular pencil the trace of the adjugate equals the sum of
all its entries. The commutator argument does not use invertibility.
-/
noncomputable section
namespace WeightedHilbert.Algebraic
open Matrix

def ones (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun _ _ => 1

def positions (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun i => (grid n i : ℂ)

theorem core_commutator (n : ℕ) (t x : ℂ) :
    positions n * core n t x - core n t x * positions n =
      (-Complex.I) • (ones n - 1) := by
  ext i j
  rw [sub_apply, positions, diagonal_mul, mul_diagonal, smul_apply, smul_eq_mul,
    sub_apply, ones, of_apply, Matrix.one_apply]
  by_cases e : i = j
  · subst j
    simp [mul_comm]
  have hg : grid n i ≠ grid n j := by
    unfold grid
    exact fun h => e (Fin.ext (Nat.cast_injective (add_right_cancel h)))
  have hz : ((grid n i - grid n j : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hg)
  rw [core, sub_apply, diagonal_apply, if_neg e, of_apply, entry, if_neg e]
  field_simp
  push_cast
  ring

private theorem trace_commutator (n : ℕ) (A V : Matrix (Fin n) (Fin n) ℂ) :
    ((V * A - A * V) * A.adjugate).trace = 0 := by
  rw [Matrix.sub_mul, trace_sub, trace_mul_comm (A * V), Matrix.mul_assoc V,
    ← Matrix.mul_assoc A.adjugate, mul_adjugate, adjugate_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, sub_self]

theorem adjugate_sum (n : ℕ) (t x : ℂ) :
    (ones n * (core n t x).adjugate).trace = (core n t x).adjugate.trace := by
  have h := trace_commutator n (core n t x) (positions n)
  rw [core_commutator, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, trace_smul,
    trace_sub, smul_eq_mul] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))

private lemma det_bordered_of_ne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (d : ℂ) (h : A.det ≠ 0) :
    (bordered A d).det = d * A.det - (ones n * A.adjugate).trace := by
  letI : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr h)
  letI : Invertible A.det := invertibleOfNonzero h
  rw [bordered, det_fromBlocks₁₁, det_unique (n := Unit), Matrix.invOf_eq, invOf_eq_inv]
  simp only [sub_apply, of_apply, mul_apply, smul_apply, smul_eq_mul, mul_one, one_mul,
    ← Finset.mul_sum, trace, diag_apply, ones]
  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ h, one_mul, mul_comm]

lemma border_nonsingular_core (n : ℕ) (t x : ℂ) (h : (core n t x).det ≠ 0) :
    (border n t x).det = ((n : ℂ)+1)*t * (core n t x).det - (core n t x).adjugate.trace := by
  rw [border, det_bordered_of_ne _ _ h, adjugate_sum]

end WeightedHilbert.Algebraic
