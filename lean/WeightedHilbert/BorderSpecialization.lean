import WeightedHilbert.BorderBasic

/-!
# Rational coefficients and specialization of the two determinants

Conjugation on the coefficient ring is transposition on both matrices.
It follows that their determinants have identically zero imaginary
component. Evaluating the two formal variables then gives the ordinary
complex determinants at arbitrary arguments.
-/
noncomputable section
namespace WeightedHilbert.Algebraic
open Matrix Polynomial

private def flipI : GaussianBi →+* GaussianBi where
  toFun z := ⟨z.re, -z.im⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_one' := by apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' a b := by apply QuadraticAlgebra.ext <;> simp ; ring
  map_mul' a b := by apply QuadraticAlgebra.ext <;> simp <;> ring

private lemma flipQ (n : ℕ) : (formalQ n).map flipI = (formalQ n)ᵀ := by
  have hoff (i j : Fin n) : offsetRat j i = -offsetRat i j := by
    rw [offsetRat, offsetRat, ← neg_sub (i.val:ℚ), div_neg]
  ext i j
  all_goals
    by_cases h : i = j
    · subst j
      simp [formalQ, flipI, offsetRat]
    · simp [formalQ, h, Ne.symm h, flipI, hoff i j]

private lemma flipBorder (n : ℕ) : (formalBorder n).map flipI = (formalBorder n)ᵀ := by
  rw [formalBorder, bordered, fromBlocks_map, flipQ, fromBlocks_transpose]
  congr 1
  · apply Matrix.ext
    intro i j
    simp
  · apply Matrix.ext
    intro i j
    simp
  · apply Matrix.ext
    intro i j
    simp [flipI]

private lemma im_det_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι GaussianBi) (hf : M.map flipI = Mᵀ) : M.det.im = 0 := by
  have he : flipI M.det = M.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hf, det_transpose]
  have h : -M.det.im = M.det.im := congrArg QuadraticAlgebra.im he
  have h₂ : (2:Bi) * M.det.im = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp h.symm
  exact (mul_eq_zero.mp h₂).resolve_left (by norm_num)

theorem formalQ_real (n : ℕ) : (formalQ n).det.im = 0 :=
  im_det_eq_zero _ (flipQ n)

theorem formalBorder_real (n : ℕ) : (formalBorder n).det.im = 0 :=
  im_det_eq_zero _ (flipBorder n)

def biEval (t x : ℂ) : Bi →+* ℂ :=
  eval₂RingHom (eval₂RingHom (algebraMap ℚ ℂ) x) t

private def gaussianEval (t x : ℂ) : GaussianBi →+* ℂ where
  toFun z := biEval t x z.re + biEval t x z.im * Complex.I
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' a b := by simp; ring
  map_mul' a b := by
    simp
    ring_nf
    rw [Complex.I_sq]
    ring

lemma biEval_t (t x : ℂ) : biEval t x X = t := eval₂_X _ _

lemma biEval_level (t x : ℂ) : biEval t x (C X) = x := by
  change eval₂ (eval₂RingHom (algebraMap ℚ ℂ) x) t (C X) = _
  rw [eval₂_C]
  exact eval₂_X _ _

lemma biEval_rat (t x : ℂ) (a : ℚ) : biEval t x (C (C a)) = a := by
  change eval₂ (eval₂RingHom (algebraMap ℚ ℂ) x) t (C (C a)) = _
  rw [eval₂_C]
  exact eval₂_C _ _

lemma weightRat_cast {n : ℕ} (i : Fin n) : (weightRat i : ℂ) = endWeight n i := by
  unfold weightRat endWeight
  push_cast
  rfl

lemma offsetRat_cast {n : ℕ} (i j : Fin n) :
    (offsetRat i j : ℂ) * Complex.I = entry n i j := by
  rw [offsetRat, entry, grid, grid, add_sub_add_right_eq_sub]
  push_cast
  ring

private lemma evalQ (n : ℕ) (t x : ℂ) :
    (formalQ n).map (gaussianEval t x) = core n t x := by
  rw [formalQ, Matrix.map_sub _ (map_sub _), Matrix.diagonal_map (map_zero _)]
  ext i j
  simp only [core, sub_apply, diagonal_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp [gaussianEval, biEval_level, biEval_rat, biEval_t, weightRat_cast, offsetRat_cast, mul_comm t]

private lemma evalBorder (n : ℕ) (t x : ℂ) :
    (formalBorder n).map (gaussianEval t x) = border n t x := by
  rw [formalBorder, border, bordered, bordered, fromBlocks_map, evalQ]
  congr 1
  · ext i j
    simp
  · ext i j
    simp
  · ext i j
    simp [gaussianEval, biEval_t]

lemma biEval_eq (p : Bi) (t x : ℂ) :
    (p.map (eval₂RingHom (algebraMap ℚ ℂ) x)).eval t = biEval t x p := by
  rw [eval_map]
  rfl

theorem D_special_eval (n : ℕ) (t x : ℂ) :
    (D_special n x).eval t = (core n t x).det := by
  have h := (gaussianEval t x).map_det (formalQ n)
  rw [RingHom.mapMatrix_apply, evalQ] at h
  rw [D_special, D, biEval_eq, ← h]
  simp [gaussianEval, formalQ_real]

theorem P_special_eval (n : ℕ) (t x : ℂ) :
    (P_special n x).eval t = (border n t x).det := by
  have h := (gaussianEval t x).map_det (formalBorder n)
  rw [RingHom.mapMatrix_apply, evalBorder] at h
  rw [P_special, P, biEval_eq, ← h]
  simp [gaussianEval, formalBorder_real]

end WeightedHilbert.Algebraic
