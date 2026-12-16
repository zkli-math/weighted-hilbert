import WeightedHilbert.CellBounds

/-!
# The sign changes in every indicated cell

At the two endpoints the products of diagonal entries have opposite
signs. This follows solely from the numbering of the cells.
-/
noncomputable section
open Finset
namespace WeightedHilbert.Cells
variable {n : ℕ} {V : Seeds}

private lemma diag_ne (h : OK n V) (i : Index n) : t n V i i ≠ 0 := by
  have he := row h i
  refine abs_pos.mp (lt_of_le_of_lt ?_ he)
  apply sum_nonneg
  intro j _
  unfold error
  split <;> positivity

private lemma product_neg (h : OK n V) (hn : n = 42 ∨ n = 43)
    {s : ℕ} (hs : s ∈ Algebraic.cells n) :
    (∏ i, mainDiag n V s i) * (∏ i, mainDiag n V (s+1) i) < 0 := by
  obtain ⟨i,hi⟩ := hit hn hs
  rw [← prod_mul_distrib,← prod_erase_mul _ _ (mem_univ i)]
  apply mul_neg_of_pos_of_neg
  · refine prod_pos fun j hj => ?_
    rw [mainDiag,mainDiag,mul_mul_mul_comm]
    apply mul_pos _ (mul_self_pos.mpr (diag_ne h j))
    have hd : cell n (idx j) ≠ s := fun e => (mem_erase.mp hj).1
      (cell_inj hn (e.trans hi.symm))
    unfold displ mid
    push_cast
    rcases lt_or_gt_of_ne hd with he | he
    · have h' : (cell n (idx j):ℝ)+1 ≤ s := by exact_mod_cast he
      exact mul_pos (by linarith) (by linarith)
    · have h' : (s:ℝ)+1 ≤ cell n (idx j) := by exact_mod_cast he
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · rw [mainDiag,mainDiag,mul_mul_mul_comm]
    apply mul_neg_of_neg_of_pos _ (mul_self_pos.mpr (diag_ne h i))
    unfold displ mid
    rw [hi]
    push_cast
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

theorem changes (h : OK n V) (hn : n = 42 ∨ n = 43)
    {s : ℕ} (hs : s ∈ Algebraic.cells n) {y : ℝ} (hy : |y| ≤ 1) :
    (matrix n V s y).det * (matrix n V (s+1) y).det < 0 := by
  have hh := mul_pos (signed h s hy) (signed h (s+1) hy)
  rw [mul_mul_mul_comm] at hh
  exact neg_of_mul_pos_left hh (product_neg h hn hs).le

end WeightedHilbert.Cells
