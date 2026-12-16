import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import WeightedHilbert.AlgebraicEigen

/-!
# Comparing the determinant with the product of prescribed entries

If a real matrix differs from a diagonal matrix by less than the
corresponding absolute entry in each row sum, the segment between
the two matrices stays nonsingular.
-/
noncomputable section
namespace WeightedHilbert.Cells
open Matrix Finset Set

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma nonsingular (A : Matrix ι ι ℝ) (d : ι → ℝ)
    (h : ∀ i, (∑ j, |A i j - diagonal d i j|) < |d i|) : A.det ≠ 0 := by
  apply det_ne_zero_of_sum_row_lt_diag
  intro i
  have ha := h i
  rw [← add_sum_erase _ _ (mem_univ i), diagonal_apply_eq] at ha
  have e : ∑ j ∈ univ.erase i, |A i j - diagonal d i j| =
      ∑ j ∈ univ.erase i, ‖A i j‖ := by
    refine sum_congr rfl fun j hj => ?_
    rw [diagonal_apply_ne d (mem_erase.mp hj).1.symm, sub_zero, Real.norm_eq_abs]
  rw [e] at ha
  rw [Real.norm_eq_abs]
  have hd := abs_sub_abs_le_abs_sub (d i) (A i i)
  rw [abs_sub_comm] at hd
  linarith only [ha,hd]

theorem det_sign (A : Matrix ι ι ℝ) (d : ι → ℝ)
    (h : ∀ i, (∑ j, |A i j - diagonal d i j|) < |d i|) :
    0 < A.det * ∏ i, d i := by
  let D := diagonal d
  let L (r : ℝ) := D + r • (A-D)
  let f (r : ℝ) := (L r).det * D.det
  have hc : Continuous f := by
    have hL : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    exact hL.matrix_det.mul continuous_const
  have hn (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : (L r).det ≠ 0 := by
    apply nonsingular _ d
    intro i
    refine lt_of_le_of_lt (sum_le_sum fun j _ => ?_) (h i)
    change |D i j + r * (A i j - D i j) - D i j| ≤ |A i j-D i j|
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hr.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hr.2
  have hD : D.det ≠ 0 := by
    simpa only [L,zero_smul,add_zero] using hn 0 (left_mem_Icc.mpr zero_le_one)
  have h0 : 0 < f 0 := by
    simpa only [f,L,zero_smul,add_zero] using mul_self_pos.mpr hD
  have h1 : 0 < f 1 := by
    by_contra! he
    obtain ⟨r,hr,hz⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
      (show (0:ℝ) ∈ Icc (f 1) (f 0) from ⟨he,h0.le⟩)
    exact mul_ne_zero (hn r hr) hD hz
  simpa only [f,L,one_smul,add_sub_cancel,D,det_diagonal,add_sub_cancel_left,
    add_sub_cancel_right] using h1

end WeightedHilbert.Cells
