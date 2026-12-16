import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The two blocks of the Sylvester matrix

If f and g have degrees m and n, respectively, the first n columns
encode multiples of f and the last m columns encode multiples of g.
The free degree parameters must be retained under base change.
-/
noncomputable section
open Polynomial Matrix
namespace WeightedHilbert.Sylvester

theorem map_resultant {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f g : R[X]) (m n : ℕ) :
    φ (Polynomial.resultant f g m n) =
      Polynomial.resultant (f.map φ) (g.map φ) m n := by
  rw [Polynomial.resultant,Polynomial.resultant,RingHom.map_det,RingHom.mapMatrix_apply]
  congr 1
  ext i j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
    simp only [sylvester,Matrix.map_apply,Matrix.of_apply,Fin.addCases_left,Fin.addCases_right] <;>
    split <;> simp [coeff_map]

variable {K : Type*} [Field K] {m n : ℕ} {f g : K[X]}

def vectorPoly (v : Fin n → K) : K[X] := ∑ i, X^i.val * C (v i)

lemma coeff_vectorPoly (v : Fin n → K) (i : Fin n) :
    (vectorPoly v).coeff i.val = v i := by
  simp [vectorPoly, finset_sum_coeff, coeff_X_pow, Fin.val_inj]

lemma degree_vectorPoly (v : Fin n → K) : (vectorPoly v).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  rw [vectorPoly, finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_mul_C, coeff_X_pow, if_neg (by omega), zero_mul]

lemma vectorPoly_eq_zero {v : Fin n → K} (h : vectorPoly v = 0) : v = 0 := by
  funext i
  rw [← coeff_vectorPoly v i, h, coeff_zero, Pi.zero_apply]

lemma coeff_product (hf : f.natDegree = m) (v : Fin n → K) (i : ℕ) :
    (f * vectorPoly v).coeff i =
      ∑ j : Fin n, (if i ∈ Set.Icc j.val (j.val + m) then f.coeff (i-j.val) else 0)*v j := by
  rw [vectorPoly, Finset.mul_sum, finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc, coeff_mul_C, coeff_mul_X_pow']
  simp only [Set.mem_Icc]
  split_ifs with h k
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  · omega
  · rfl

lemma coeff_above (hf : f.natDegree = m) (v : Fin n → K) {i : ℕ} (hi : n+m ≤ i) :
    (f * vectorPoly v).coeff i = 0 := by
  rw [coeff_product hf]
  apply Finset.sum_eq_zero
  intro j _
  rw [if_neg (by simp only [Set.mem_Icc]; omega), zero_mul]

def first (m n : ℕ) (v : Fin (n+m) → K) : Fin n → K := fun i => v (Fin.castAdd m i)
def last (m n : ℕ) (v : Fin (n+m) → K) : Fin m → K := fun i => v (Fin.natAdd n i)

def combination (f g : K[X]) (m n : ℕ) (v : Fin (n+m) → K) : K[X] :=
  f * vectorPoly (first m n v) + g * vectorPoly (last m n v)

lemma coeff_combination (hf : f.natDegree = m) (hg : g.natDegree = n)
    (v : Fin (n+m) → K) (i : Fin (n+m)) :
    (combination f g m n v).coeff i.val = (sylvester f g m n *ᵥ v) i := by
  rw [combination, coeff_add, coeff_product hf, coeff_product hg, Matrix.mulVec,
    dotProduct, Fin.sum_univ_add]
  simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, first,last]

lemma eq_combination (hf : f.natDegree = m) (hg : g.natDegree = n)
    {v : Fin (n+m) → K} {p : K[X]} (hp : p.degree < ↑(n+m))
    (h : sylvester f g m n *ᵥ v = fun i => p.coeff i.val) :
    combination f g m n v = p := by
  ext i
  rcases lt_or_ge i (n+m) with hi | hi
  · exact (coeff_combination hf hg v ⟨i,hi⟩).trans (congrFun h ⟨i,hi⟩)
  · rw [combination, coeff_add, coeff_above hf _ hi, coeff_above hg _ (by omega),
      zero_add, (degree_lt_iff_coeff_zero p _).mp hp _ hi]

end WeightedHilbert.Sylvester
