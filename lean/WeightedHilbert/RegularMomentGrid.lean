import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import WeightedHilbert.RegularMomentBasic
import Arithmetic.RegularMomentEdges

/-!
# The 608 cells and their visiting order
-/
noncomputable section
open Set MeasureTheory
namespace WeightedHilbert.RegularMoment

def point (k : ℕ) : ℝ := (edge k : ℝ) / 32

/-- On the open interval, a displacement to the right is later precisely
when it is greater than s. The second alternative allows all remaining
right-hand sites to be absent. -/
structure Cell (n s : ℕ) (l r : ℝ) : Prop where
  nonneg : 0 ≤ l
  lt : l < r
  lower : (s : ℝ) ≤ 2*l
  upper : n ≤ s+1 ∨ 2*r ≤ (s : ℝ)+1

set_option maxRecDepth 5000 in
private theorem grid_checks : ∀ k : Fin 608, edge k < edge (k.val+1) ∧
    edge (k.val+1) ≤ 32*2^18 ∧ 16 * skip k ≤ edge k ∧
    (55 ≤ skip k+1 ∨ edge (k.val+1) ≤ 16*(skip k+1)) := by decide +kernel

theorem point_zero : point 0 = 0 := by
  rw [point, show edge 0 = 0 by decide]
  norm_num

theorem point_last : point 608 = 2^18 := by
  rw [point, show edge 608 = 8388608 by decide]
  norm_num

theorem point_nonneg (k : ℕ) : 0 ≤ point k := by
  unfold point
  positivity

theorem point_lt {k : ℕ} (hk : k < 608) : point k < point (k+1) := by
  have h : edge k < edge (k+1) := (grid_checks ⟨k,hk⟩).1
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (by norm_num)

theorem point_le {k : ℕ} (hk : k < 608) : point (k+1) ≤ 2^18 := by
  have h : edge (k+1) ≤ 32*2^18 := (grid_checks ⟨k,hk⟩).2.1
  have h' : (edge (k+1) : ℝ) ≤ 32*2^18 := by exact_mod_cast h
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 32)).mpr (by linarith)

theorem cell {k n : ℕ} (hn : n ≤ 55) (hk : k < 608) :
    Cell n (skip k) (point k) (point (k+1)) := by
  obtain ⟨hl,hu⟩ := (grid_checks ⟨k,hk⟩).2.2
  refine ⟨point_nonneg _, point_lt hk, ?_, ?_⟩
  · have h : 16 * (skip k : ℝ) ≤ edge k := by exact_mod_cast hl
    unfold point
    linarith
  · rcases hu with hu|hu
    · exact Or.inl (hn.trans hu)
    · right
      have h : (edge (k+1) : ℝ) ≤ 16 * ((skip k : ℝ)+1) := by exact_mod_cast hu
      unfold point
      linarith

theorem grid_sum {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 (2^18))) :
    ∑ k ∈ Finset.range 608, (∫ v in Ioo (point k) (point (k+1)), f v) =
      ∫ v in Ioo 0 (2^18), f v := by
  have hi (k : ℕ) (hk : k < 608) : IntervalIntegrable f volume (point k) (point (k+1)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (point_lt hk).le).mpr
      (hf.mono_set (Ioo_subset_Ioo (point_nonneg _) (point_le hk)))
  have ht := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [point_zero, point_last, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2^18),
    integral_Ioc_eq_integral_Ioo] at ht
  refine Eq.trans ?_ ht
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [intervalIntegral.integral_of_le (point_lt (Finset.mem_range.mp hk)).le,
    integral_Ioc_eq_integral_Ioo]

end WeightedHilbert.RegularMoment
