import WeightedHilbert.BorderSpecialization

/-!
# The parameter degree and the bordered residual

The t coefficient of the pencil is a nonsingular diagonal matrix.
Its determinant gives the common leading coefficient before and after
specialization of the level.
-/
noncomputable section
namespace WeightedHilbert.Algebraic
open Matrix Polynomial

variable {n : ℕ}

private lemma scalar_schur (A : Matrix (Fin n) (Fin n) ℂ) (d : ℂ) (hd : d ≠ 0) :
    (bordered A d).det = d * (A - Matrix.of (fun _ _ => 1/d)).det := by
  let U : Matrix Unit Unit ℂ := Matrix.of fun _ _ => d
  let V : Matrix Unit Unit ℂ := Matrix.of fun _ _ => 1/d
  letI : Invertible U := {
    invOf := V
    invOf_mul_self := by
      ext i j
      simp [U,V,Matrix.mul_apply,hd]
    mul_invOf_self := by
      ext i j
      simp [U,V,Matrix.mul_apply,hd] }
  let L : Matrix (Fin n) Unit ℂ := Matrix.of fun _ _ => 1
  let R : Matrix Unit (Fin n) ℂ := Matrix.of fun _ _ => 1
  change (fromBlocks A L R U).det = _
  have he : L * ⅟U * R = Matrix.of (fun _ _ => 1/d) := by
    change L * V * R = _
    ext i j
    simp [L,V,R,Matrix.mul_apply]
  rw [det_fromBlocks₂₂, he, det_unique]
  rfl

/-- Completing the last square, expressed as a determinant equality. -/
theorem P_special_residual (n : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (P_special n x).eval (t : ℂ) = ((n : ℂ)+1) * t * (residual n t x).det := by
  have hd : (n:ℂ)+1 ≠ 0 := by
    exact_mod_cast (show n + 1 ≠ 0 by omega)
  have hn := mul_ne_zero hd (Complex.ofReal_ne_zero.mpr ht.ne')
  rw [P_special_eval, border, scalar_schur _ _ hn]
  unfold residual
  rw [mul_comm (t:ℂ) ((n:ℂ)+1)]
  rfl

theorem border_hermitian (n : ℕ) (t x : ℝ) : (border n t x).IsHermitian := by
  apply Matrix.IsHermitian.ext
  rintro (i|i) (j|j)
  · simp only [border, bordered, fromBlocks_apply₁₁, core, sub_apply, of_apply,
      star_sub, entry_star, diagonal_apply]
    by_cases e : i = j
    · subst j
      simp
    · simp [e, Ne.symm e]
  all_goals simp [border, bordered, mul_comm]

theorem P_special_real (n : ℕ) (t x : ℝ) :
    ((P_special n x).eval (t : ℂ)).im = 0 := by
  rw [P_special_eval, ← Complex.conj_eq_iff_im, ← Complex.star_def, ← det_conjTranspose,
    (border_hermitian n t x).eq]

def tCoefficient (n : ℕ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ :=
  diagonal (Sum.elim (fun i => -(endWeight n i : ℂ)) (fun _ => (n:ℂ)+1))

def high (n : ℕ) : ℚ :=
  ((n:ℚ)+1) * (-1)^n * ∏ i : Fin n, weightRat i

lemma high_ne_zero (n : ℕ) : high n ≠ 0 := by
  unfold high
  refine mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero _ (by norm_num))) ?_
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  have h : (i.val:ℚ) < n := by exact_mod_cast i.isLt
  have hd := sub_pos.mpr h
  unfold weightRat
  positivity

lemma tCoefficient_det (n : ℕ) : (tCoefficient n).det = (high n : ℂ) := by
  rw [tCoefficient, det_diagonal, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), high]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  push_cast
  simp only [weightRat_cast]
  ring

private lemma pencil_eval (n : ℕ) (t x : ℂ) :
    (evalRingHom t).mapMatrix
      ((X : Polynomial ℂ) • (tCoefficient n).map C + (border n 0 x).map C) =
      border n t x := by
  rw [RingHom.mapMatrix_apply]
  apply Matrix.ext
  rintro (i|i) (j|j)
  · simp only [map_apply, add_apply, smul_apply, smul_eq_mul, coe_evalRingHom,
      eval_add, eval_mul, eval_X, eval_C, border, bordered, fromBlocks_apply₁₁, core,
      tCoefficient, diagonal_apply, sub_apply, of_apply, Sum.elim_inl, Sum.inl.injEq]
    split_ifs <;> ring
  all_goals simp [border, bordered, tCoefficient, mul_comm]

lemma P_special_matrix (n : ℕ) (x : ℂ) :
    P_special n x =
      det ((X : Polynomial ℂ) • (tCoefficient n).map C + (border n 0 x).map C) := by
  apply Polynomial.funext
  intro t
  rw [P_special_eval, ← coe_evalRingHom, RingHom.map_det, pencil_eval]

theorem P_special_coeff (n : ℕ) (x : ℂ) :
    (P_special n x).coeff (n+1) = (high n : ℂ) := by
  have h := coeff_det_X_add_C_card (tCoefficient n) (border n 0 x)
  rw [P_special_matrix]
  simpa [tCoefficient_det] using h

theorem P_special_natDegree (n : ℕ) (x : ℂ) : (P_special n x).natDegree = n+1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [P_special_matrix]
    simpa using natDegree_det_X_add_C_le (tCoefficient n) (border n 0 x)
  · rw [P_special_coeff]
    exact_mod_cast high_ne_zero n

lemma level_ext {p q : Polynomial ℚ}
    (h : ∀ x : ℂ, eval₂RingHom (algebraMap ℚ ℂ) x p = eval₂RingHom (algebraMap ℚ ℂ) x q) :
    p = q := by
  apply Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  apply Polynomial.funext
  intro x
  rw [eval_map, eval_map]
  exact h x

theorem P_coeff (n : ℕ) : (P n).coeff (n+1) = C (high n) := by
  apply level_ext
  intro x
  rw [← coeff_map, show (P n).map (eval₂RingHom (algebraMap ℚ ℂ) x) = P_special n x from rfl,
    P_special_coeff]
  exact (eval₂_C (algebraMap ℚ ℂ) x (a := high n)).symm

theorem P_natDegree (n : ℕ) : (P n).natDegree = n+1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    apply level_ext
    intro x
    rw [← coeff_map, map_zero]
    exact coeff_eq_zero_of_natDegree_lt ((P_special_natDegree n x).trans_lt hk)
  · rw [P_coeff]
    exact C_ne_zero.mpr (high_ne_zero n)

theorem P_leadingCoeff (n : ℕ) : (P n).leadingCoeff = C (high n) := by
  rw [← coeff_natDegree, P_natDegree, P_coeff]

end WeightedHilbert.Algebraic
