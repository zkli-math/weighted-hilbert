import WeightedHilbert.RegularProfilesBasic

/-!
# Exact expansion of a regular ray price

Section 8.2. Factoring out the first displacement gives the backward
recursion and preserves the terminal contribution exactly.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators
namespace WeightedHilbert.Regular

open Stopping
variable {n : ℕ}

private def priceTerm (m : Fin n → ℝ) (i : Fin n) (y : ℝ) (k : Fin n) : ℝ :=
  if i < k then
    let h := 1 + (grid n k - grid n i - 1) * y
    y / h ^ 2 * J₀ m k (y / h)
  else 0

private lemma price_factor {y : ℝ} (hy : 0 < y) (d : ℝ) :
    1 + (d+1) * y = (1+y) * (1 + d * (y / (1+y))) := by
  field_simp
  ring

private lemma step_term (m : Fin n → ℝ) {i j : Fin n}
    (h : i.val + 1 = j.val) {y : ℝ} (hy : 0 < y) (k : Fin n) (hk : k ≠ j) :
    priceTerm m i y k = 1 / (1+y) * priceTerm m j (y / (1+y)) k := by
  have hiff : i < k ↔ j < k := by
    simp only [Fin.lt_def]
    have hne : k.val ≠ j.val := fun e => hk (Fin.ext e)
    omega
  by_cases h' : i < k
  · simp only [priceTerm, if_pos h', if_pos (hiff.mp h')]
    have hn : (i.val : ℝ) + 1 = j.val := by exact_mod_cast h
    have hg : grid n k - grid n i - 1 = (grid n k - grid n j - 1) + 1 := by
      unfold grid
      linarith
    rw [hg, price_factor hy, mul_pow, div_mul_eq_div_div, div_mul_eq_div_div, sq (1+y),
      div_mul_eq_div_div]
    ring
  · simp [priceTerm, h', mt hiff.mpr h']

private lemma sum_step (m : Fin n → ℝ) {i j : Fin n}
    (h : i.val + 1 = j.val) {y : ℝ} (hy : 0 < y) :
    (∑ k, priceTerm m i y k) =
      y * J₀ m j y + 1 / (1+y) * ∑ k, priceTerm m j (y / (1+y)) k := by
  have hi : i < j := by change i.val < j.val; omega
  have hn : (i.val : ℝ) + 1 = j.val := by exact_mod_cast h
  have hg : grid n j - grid n i - 1 = 0 := by unfold grid; linarith
  rw [← Finset.add_sum_erase Finset.univ (priceTerm m i y) (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (priceTerm m j (y / (1+y))) (Finset.mem_univ j),
    show priceTerm m i y j = y * J₀ m j y by simp [priceTerm, hi, hg],
    show priceTerm m j (y / (1+y)) j = 0 by simp [priceTerm], zero_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k hk => step_term m h hy k (Finset.mem_erase.mp hk).1

/-- Equation (8.6) at every nonterminal index. -/
theorem P_next (m : Fin n → ℝ) (D : ℝ) {i j : Fin n} (h : i.val + 1 = j.val)
    {y : ℝ} (hy : 0 < y) :
    P m D i y = B (ray m D j) (ray m D j.rev) y 1 := by
  have hn : (i.val : ℝ) + 1 = j.val := by exact_mod_cast h
  have hd : (n : ℝ) - 1 - i.val = ((n : ℝ) - 1 - j.val) + 1 := by linarith
  rw [B, J_one]
  change D / (1 + ((n : ℝ) - 1 - i.val) * y) + (∑ k, priceTerm m i y k) =
    y * J₀ m j y + 1 / (1+y) * (D / (1 + ((n : ℝ) - 1 - j.val) * (y / (1+y))) +
      ∑ k, priceTerm m j (y / (1+y)) k)
  rw [sum_step m h hy, hd, price_factor hy, div_mul_eq_div_div]
  ring

lemma passing_one (m : Fin n → ℝ) (D : ℝ) (i : Fin n) (y : ℝ) :
    passing (ray m D i) (ray m D i.rev) y 1 1 = y * J₀ m i y := by
  simp only [passing, forward, backward, k_one, J₀]

def unitRight (m : Fin n → ℝ) (D : ℝ) (i : Fin n) : ℝ :=
  rightSum (grid n) 1 (ray m D) (fun j => ray m D j.rev) 1 1 i

/-- The only excess over the true cost in this direction is the terminal reserve. -/
lemma P_one (m : Fin n → ℝ) (D : ℝ) (i : Fin n) :
    P m D i 1 = D / ((n : ℝ) - i.val) + unitRight m D i := by
  unfold P unitRight rightSum
  rw [show 1 + ((n : ℝ) - 1 - i.val) * 1 = n - (i.val : ℝ) by ring]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · simp only [if_pos h, Pi.one_apply, mul_one, add_sub_cancel, passing_one]
    rw [sq, div_mul_eq_div_div]
    ring
  · simp [h]

lemma grid_rev (i : Fin n) : grid n i.rev = (n : ℝ) + 1 - grid n i := by
  have h : i.val + 1 ≤ n := i.isLt
  simp only [grid, Fin.val_rev, Nat.cast_sub h, Nat.cast_add, Nat.cast_one]
  ring

lemma rightSum_rev (m : Fin n → ℝ) (D : ℝ) (i : Fin n) :
    rightSum (fun j => -grid n j.rev) 1 (ray m D) (fun j => ray m D j.rev) 1 1 i =
      unitRight m D i := by
  unfold unitRight rightSum
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [grid_rev, neg_sub_neg, sub_sub_sub_cancel_left]

end WeightedHilbert.Regular
