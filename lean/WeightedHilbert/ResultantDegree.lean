import WeightedHilbert.ResultantWeights
import WeightedHilbert.IsolationBorder

/-!
# Bounding the degree of the exact resultant

Column t^j P_n has weight n+1+j. Row i has weight i, with an extra 2
on row 0. Every nonzero entry has degree at most the difference of the
two weights. Each term of the determinant visits each row and column once.
-/
noncomputable section
namespace WeightedHilbert.Isolation
open Algebraic Matrix Polynomial Finset

namespace Weights

def row (i : Fin 87) : ℕ := i.val + if i.val = 0 then 2 else 0

def col (j : Fin (44 + 43)) : ℕ :=
  Fin.addCases (fun r : Fin 44 => r.val+43) (fun r : Fin 43 => r.val+44) j

lemma totals : (∑ j, col j) = 1890 + ∑ i, row i := by decide +kernel

def M := sylvester (P 42) (P 43) 43 44

lemma entry' (n j : ℕ) (i : Fin 87) (hi : j ≤ i.val)
    (h : (P n).coeff (i.val-j) ≠ 0) :
    ((P n).coeff (i.val-j)).natDegree + row i ≤ j+(n+1) := by
  have hc := coeff_natDegree (p := (P n).coeff (i.val-j))
  have ht := (total_P n) (i.val-j) _ (hc.trans_ne (leadingCoeff_ne_zero.mpr h))
  unfold row
  split_ifs with he
  · have he' : i.val-j = 0 := by omega
    rw [he'] at h hc ⊢
    have := constant_P n (hc.trans_ne (leadingCoeff_ne_zero.mpr h))
    omega
  · omega

lemma entry (i : Fin 87) (j : Fin (44 + 43)) (h : M i j ≠ 0) :
    (M i j).natDegree + row i ≤ col j := by
  revert h
  refine Fin.addCases (fun r => ?_) (fun r => ?_) j <;>
    simp only [M,sylvester,Matrix.of_apply,col,Fin.addCases_left,Fin.addCases_right,Set.mem_Icc] <;>
    split_ifs with he <;> intro hn
  · exact entry' 42 _ i he.1 hn
  · exact (hn rfl).elim
  · exact entry' 43 _ i he.1 hn
  · exact (hn rfl).elim

lemma term (σ : Equiv.Perm (Fin 87)) :
    (∏ j, M (σ j) j).natDegree ≤ 1890 := by
  by_cases hp : ∏ j, M (σ j) j = 0
  · simp [hp]
  refine (natDegree_prod_le _ _).trans ?_
  have hi := Finset.sum_le_sum (s := univ) (fun j hj =>
    entry (σ j) j (prod_ne_zero_iff.mp hp j hj))
  rw [sum_add_distrib,Equiv.sum_comp σ row,totals] at hi
  exact Nat.le_of_add_le_add_right hi

end Weights

theorem answerPolynomial_degree_le : answerPolynomial.natDegree ≤ 1890 := by
  rw [answerPolynomial,Polynomial.resultant,← Weights.M,Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h
  · rw [h,one_smul]
    exact Weights.term σ
  · rw [h,Units.smul_def,Units.val_neg,Units.val_one,neg_one_smul,natDegree_neg]
    exact Weights.term σ

end WeightedHilbert.Isolation
