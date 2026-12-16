import WeightedHilbert.BorderCommutator

/-!
# The derivative of the unbordered determinant

The product rule applied to the permutation expansion differentiates
one column at a time. When each derivative column is a basis vector,
the corresponding determinant is a diagonal entry of the adjugate.
-/
noncomputable section
namespace WeightedHilbert.Algebraic
open Matrix Polynomial

section Derivative
variable {ι R : Type} [DecidableEq ι] [CommRing R]

private lemma derivative_product (s : Finset ι) (f : ι → Polynomial R) :
    derivative (∏ i ∈ s, f i) =
      ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * derivative (f i) :=
  derivative_prod (s := s.val) (f := f)

theorem derivative_det_of_columns [Fintype ι] (M : Matrix ι ι (Polynomial R))
    (h : ∀ i j, derivative (M i j) = (Pi.single j 1 : ι → Polynomial R) i) :
    derivative M.det = M.adjugate.trace := by
  rw [det_apply', map_sum]
  simp only [derivative_mul, derivative_intCast, zero_mul, zero_add, derivative_product, Finset.mul_sum]
  rw [Finset.sum_comm, trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, ← transpose_apply M.adjugate i i, adjugate_transpose,
    adjugate_apply, updateRow_transpose, det_transpose, det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Finset.prod_erase_mul Finset.univ (fun j => M.updateCol i (Pi.single i 1) (σ j) j)
    (Finset.mem_univ i), updateCol_self, h]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  exact (Matrix.updateCol_ne (Finset.mem_erase.mp hj).1).symm

end Derivative

/-- Keep X indeterminate and fix the value of t. -/
def levelCore (n : ℕ) (t : ℂ) : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
  (X : Polynomial ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ).map C + (core n t 0).map C

lemma levelCore_eval (n : ℕ) (t x : ℂ) :
    (evalRingHom x).mapMatrix (levelCore n t) = core n t x := by
  rw [RingHom.mapMatrix_apply]
  ext i j
  by_cases h : i = j
  · subst j
    simp [levelCore, core]
    ring
  · simp [levelCore, core, h]

lemma levelCore_det_ne (n : ℕ) (t : ℂ) : (levelCore n t).det ≠ 0 := by
  have he : (levelCore n t).det.coeff n = 1 := by
    simpa [levelCore] using
      coeff_det_X_add_C_card (1 : Matrix (Fin n) (Fin n) ℂ) (core n t 0)
  intro hz
  simp [hz] at he

theorem derivative_levelCore_det (n : ℕ) (t : ℂ) :
    derivative (levelCore n t).det = (levelCore n t).adjugate.trace := by
  apply derivative_det_of_columns
  intro i j
  by_cases h : i = j
  · subst j
    simp [levelCore]
  · simp [levelCore, h]

lemma derivative_levelCore_eval (n : ℕ) (t x : ℂ) :
    (derivative (levelCore n t).det).eval x = (core n t x).adjugate.trace := by
  rw [derivative_levelCore_det, ← coe_evalRingHom, AddMonoidHom.map_trace,
    ← RingHom.mapMatrix_apply, RingHom.map_adjugate, levelCore_eval]

end WeightedHilbert.Algebraic
