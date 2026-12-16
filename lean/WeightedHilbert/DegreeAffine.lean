import WeightedHilbert.DegreeReduction
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The missing two powers of the level

Suppose that the diagonal of the level coefficient vanishes at one
index o and that the constant term at (o,o) is zero. Multiplying row
and column o by X leaves the pencil linear. We read off both a degree
bound and the coefficient at that bound.
-/
noncomputable section
namespace WeightedHilbert.Degree
open Polynomial Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

def pencil (D : ι → R) (B : Matrix ι ι R) : R[X] :=
  ((X:R[X]) • (diagonal D).map C + B.map C).det

def headMatrix (o : ι) (D : ι → R) (B : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun i j => if i = o ∨ j = o then B i j else (diagonal D) i j

def tailMatrix (o : ι) (B : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun i j => if i = o ∨ j = o then 0 else B i j

variable {o : ι} {D : ι → R} {B : Matrix ι ι R}

lemma shift_pencil (hd : D o = 0) (hb : B o o = 0) :
    (X:R[X])^2 * pencil D B =
      ((X:R[X]) • (headMatrix o D B).map C + (tailMatrix o B).map C).det := by
  let U := diagonal (fun i : ι => if i = o then (X:R[X]) else 1)
  have hu : U.det = X := by simp [U,det_diagonal]
  have he : U * ((X:R[X]) • (diagonal D).map C + B.map C) * U =
      (X:R[X]) • (headMatrix o D B).map C + (tailMatrix o B).map C := by
    apply Matrix.ext
    intro i j
    rw [mul_diagonal, diagonal_mul]
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,
      headMatrix,tailMatrix,Matrix.of_apply,diagonal_apply]
    by_cases hi : i = o <;> by_cases hj : j = o
    · subst i; subst j; simp [hd,hb]
    · subst i; simp [hj,Ne.symm hj]
    · subst j; simp [hi]
    · simp [hi,hj]
  rw [← he, det_mul, det_mul, hu, pencil]
  ring

lemma pencil_degree {d : ℕ} (hn : Fintype.card ι = d+2) (hd : D o = 0) (hb : B o o = 0) :
    (pencil D B).natDegree ≤ d ∧ (pencil D B).coeff d = (headMatrix o D B).det := by
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [← coeff_X_pow_mul _ 2, shift_pencil hd hb]
    exact coeff_eq_zero_of_natDegree_lt
      ((natDegree_det_X_add_C_le _ _).trans_lt (by omega))
  · rw [← coeff_X_pow_mul _ 2, shift_pencil hd hb, ← hn, coeff_det_X_add_C_card]

lemma eval_pencil {S : Type*} [CommRing S] (φ : R →+* S) (z : S) :
    eval₂ φ z (pencil D B) = (z • diagonal (φ ∘ D) + B.map φ).det := by
  rw [pencil, ← coe_eval₂RingHom, RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    coe_eval₂RingHom, diagonal_apply, Function.comp_apply]
  split_ifs <;> simp
  ring

omit [Fintype ι] in
lemma map_headMatrix {S : Type*} [CommRing S] (φ : R →+* S) :
    (headMatrix o D B).map φ = headMatrix o (φ ∘ D) (B.map φ) := by
  ext i j
  simp only [headMatrix,Matrix.map_apply, Matrix.of_apply,diagonal_apply,Function.comp_apply]
  split_ifs <;> simp


/-- The exceptional row tests the unique possible null direction. -/
theorem head_ne_zero {K : Type*} [Field K] {d h : ι → K} {b : Matrix ι ι K}
    (hd : ∀ i, i ≠ o → d i ≠ 0) (hb : b o o = 0)
    (hc : ∀ i, i ≠ o → b i o = -(d i * h i))
    (hs : (∑ j, b o j * h j) ≠ 0) :
    (headMatrix o d b).det ≠ 0 := by
  intro he
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have hl (i : ι) (hi : i ≠ o) : v i = h i * v o := by
    have hr (j : ι) : headMatrix o d b i j =
        diagonal d i j + (if o = j then b i o else 0) := by
      by_cases hj : j = o
      · subst j
        simp [headMatrix, diagonal_apply,hi]
      · simp [headMatrix,hi,hj,Ne.symm hj]
    have h₁ := congrFun he i
    simp only [mulVec,dotProduct,Pi.zero_apply,hr,add_mul,Finset.sum_add_distrib,
      diagonal_apply,ite_mul,zero_mul, Finset.sum_ite_eq,Finset.mem_univ,ite_true] at h₁
    rw [hc i hi] at h₁
    apply mul_left_cancel₀ (hd i hi)
    linear_combination h₁
  have hv₀ : v o = 0 := by
    have ho := congrFun he o
    simp only [mulVec,dotProduct,Pi.zero_apply,headMatrix,Matrix.of_apply, true_or,
      ↓reduceIte] at ho
    refine (mul_eq_zero.mp ?_).resolve_left hs
    rw [Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl ?_) ho
    intro j _
    by_cases hj : j = o
    · subst j; simp [hb]
    · rw [hl j hj, mul_assoc]
  apply hv
  funext i
  by_cases hi : i = o
  · subst i; exact hv₀
  · simp [hl i hi,hv₀]

end WeightedHilbert.Degree

