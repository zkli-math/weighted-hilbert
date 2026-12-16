import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import WeightedHilbert.RegularMomentGrid

/-!
# Later sites, the denominator, and its first two derivatives

Fixing the visiting order on an open cell removes the moving cutoff from
the derivatives. The formulas also apply to arbitrary points with the
indicated displacement threshold.
-/
noncomputable section
open Set
namespace WeightedHilbert.RegularMoment

variable {n s : ℕ} {v l r : ℝ} {m : Fin n → ℝ}

def InOrder (n s : ℕ) (v : ℝ) : Prop :=
  0 < v ∧ (s : ℝ) ≤ 2*v ∧ (n ≤ s+1 ∨ 2*v < (s : ℝ)+1)

theorem Cell.order (hc : Cell n s l r) (hv : v ∈ Ioo l r) : InOrder n s v := by
  refine ⟨hc.nonneg.trans_lt hv.1, le_trans hc.lower (by linarith [hv.1]), ?_⟩
  rcases hc.upper with h|h
  · exact Or.inl h
  · exact Or.inr (by linarith [hv.2])

def offset (i j : ℕ) (v : ℝ) : ℝ := (j : ℝ) - i - v

theorem later_iff (ho : InOrder n s v) (i j : Fin n) :
    grid n j < grid n i ∨ grid n i + 2*v < grid n j ↔
      j.val < i.val ∨ i.val+s < j.val := by
  unfold grid
  rw [add_lt_add_iff_right, Nat.cast_lt]
  apply or_congr Iff.rfl
  constructor
  · intro h
    have h' : (i.val : ℝ)+s < j.val := by linarith [ho.2.1]
    exact_mod_cast h'
  · intro h
    rcases ho.2.2 with hs|hs
    · omega
    have hh : (i.val : ℝ)+s+1 ≤ j.val := by exact_mod_cast (show i.val+s+1 ≤ j.val by omega)
    linarith

theorem offset_ne (ho : InOrder n s v) (i j : Fin n) (hj : j.val < i.val ∨ i.val+s < j.val) :
    offset i j v ≠ 0 := by
  have h := (later_iff ho i j).mpr hj
  unfold grid at h
  unfold offset
  rcases h with h|h
  · exact (show (j.val : ℝ) - i.val - v < 0 by linarith [ho.1]).ne
  · exact (show (0:ℝ) < j.val - (i.val : ℝ) - v by linarith [ho.1]).ne'

def pool (m : Fin n → ℝ) (i : Fin n) (s d : ℕ) (v : ℝ) : ℝ :=
  ∑ j : Fin n, if j.val < i.val ∨ i.val+s < j.val then m j / offset i j v ^ d else 0

def base (m : Fin n → ℝ) (i : Fin n) (s : ℕ) (v : ℝ) : ℝ := 1 + pool m i s 2 v

def baseSlope (m : Fin n → ℝ) (i : Fin n) (s : ℕ) (v : ℝ) : ℝ := 2 * pool m i s 3 v

def baseSecond (m : Fin n → ℝ) (i : Fin n) (s : ℕ) (v : ℝ) : ℝ := 6 * pool m i s 4 v

theorem base_pos (hm : ∀ j, 0 < m j) (i : Fin n) (s : ℕ) (v : ℝ) :
    0 < base m i s v := by
  refine add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => ?_)
  split
  · exact div_nonneg (hm j).le (sq_nonneg _)
  · exact le_rfl

theorem K_formula (m : Fin n → ℝ) (i : Fin n) (ho : InOrder n s v) :
    Regular.K m i v = Real.log (1 + m i / (base m i s v * v^2)) := by
  have hsum : (∑ j : Fin n, if grid n j < grid n i ∨ grid n i + 2*v < grid n j then
       pole (grid n) m j (grid n i + v) else 0) = pool m i s 2 v := by
    unfold pool
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [later_iff ho]
    rw [pole, show grid n i + v - grid n j = -offset i j v by unfold grid offset; ring, neg_sq]
  rw [Regular.K, hsum, base]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

theorem pool_deriv (m : Fin n → ℝ) (i : Fin n) (ho : InOrder n s v)
    {d : ℕ} (hd : d = 2 ∨ d = 3) :
    HasDerivAt (pool m i s d) ((d:ℝ) * pool m i s (d+1) v) v := by
  unfold pool
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum (A := fun j : Fin n => fun x : ℝ =>
    if j.val < i.val ∨ i.val+s < j.val then m j / offset i j x ^ d else 0) ?_
  intro j _
  by_cases hj : j.val < i.val ∨ i.val+s < j.val
  · simp only [if_pos hj]
    have hz := offset_ne ho i j hj
    have hf : HasDerivAt (offset i j) (-1) v :=
      (hasDerivAt_id' v).const_sub ((j.val : ℝ)-i.val)
    refine ((hasDerivAt_const v (m j)).div (hf.pow d) (pow_ne_zero _ hz)).congr_deriv ?_
    rcases hd with rfl|rfl <;> norm_num <;> field_simp
  · simp only [if_neg hj, mul_zero]
    exact hasDerivAt_const _ _

theorem base_deriv (m : Fin n → ℝ) (i : Fin n) (ho : InOrder n s v) :
    HasDerivAt (base m i s) (baseSlope m i s v) v := by
  refine ((pool_deriv m i ho (Or.inl rfl)).const_add 1).congr_deriv ?_
  norm_num [baseSlope]

theorem slope_deriv (m : Fin n → ℝ) (i : Fin n) (ho : InOrder n s v) :
    HasDerivAt (baseSlope m i s) (baseSecond m i s v) v := by
  refine ((pool_deriv m i ho (Or.inr rfl)).const_mul 2).congr_deriv ?_
  norm_num [baseSecond]
  ring

end WeightedHilbert.RegularMoment
