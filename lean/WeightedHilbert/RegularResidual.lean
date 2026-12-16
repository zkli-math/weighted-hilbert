import WeightedHilbert.RegularSystem
import WeightedHilbert.RegularMassChecks
import WeightedHilbert.BoxReal

/-!
# Interpretation of the integer residuals

The array is interpreted as a complex vector only here. Clearing
denominators is exact for every nonzero grid distance. On the diagonal,
both integer and field division by zero give zero.
-/
noncomputable section
open ComplexConjugate
namespace WeightedHilbert.Regular

variable {n : ℕ}

theorem massTest_valid (hn : 33 ≤ n) (hn' : n ≤ 55) : massTest n = true := by
  interval_cases n
  · exact massTest_33
  · exact massTest_34
  · exact massTest_35
  · exact massTest_36
  · exact massTest_37
  · exact massTest_38
  · exact massTest_39
  · exact massTest_40
  · exact massTest_41
  · exact massTest_42
  · exact massTest_43
  · exact massTest_44
  · exact massTest_45
  · exact massTest_46
  · exact massTest_47
  · exact massTest_48
  · exact massTest_49
  · exact massTest_50
  · exact massTest_51
  · exact massTest_52
  · exact massTest_53
  · exact massTest_54
  · exact massTest_55

namespace Approx

open Pencil

def vector (w : Array GI) (i : Fin n) : ℂ :=
  ⟨(w[i.val]!.1 : ℝ)/unit, (w[i.val]!.2 : ℝ)/unit⟩

theorem unit_pos : (0:ℝ) < unit := by norm_num [unit]
theorem den_pos : (0:ℝ) < denominator := by norm_num [denominator]
theorem com_pos : (0:ℝ) < common := by norm_num [common]
theorem row_pos : (0:ℝ) < rowScale := by
  rw [rowScale,Int.cast_mul,Int.cast_mul]
  exact mul_pos (mul_pos com_pos den_pos) unit_pos

private theorem common_dvd : ∀ i : Fin 55, ((i.val : ℤ)+1) ∣ common := by
  decide +kernel

private theorem exact_quotient (i : ℤ) (hl : -55 ≤ i) (hr : i ≤ 55) :
    ((common/i:ℤ):ℝ) = (common:ℝ) / i := by
  by_cases h : i = 0
  · simp [h]
  apply Int.cast_div _ (Int.cast_ne_zero.mpr h)
  rcases lt_or_gt_of_ne h with hi|hi
  · let j : Fin 55 := ⟨(-i-1).toNat,by omega⟩
    have hj : (j.val:ℤ)+1 = -i := by dsimp [j]; omega
    simpa only [hj,neg_dvd] using common_dvd j
  · let j : Fin 55 := ⟨(i-1).toNat,by omega⟩
    have hj : (j.val:ℤ)+1 = i := by dsimp [j]; omega
    simpa only [hj] using common_dvd j

private theorem isum_eq (f : ℕ → ℤ) (n : ℕ) :
    isum f n = ∑ j : Fin n, f j.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [isum]
  | succ n ih => rw [isum,Finset.sum_range_succ,ih]

theorem rowSum_eq (hn : n ≤ 55) (w : Array GI) (i : Fin n) (g : GI → ℤ) :
    (denominator:ℝ) * (rowSum w n i.val g:ℝ) = (rowScale:ℝ) *
      ∑ j : Fin n, ((g w[j.val]! : ℝ)/unit)/(grid n i - grid n j) := by
  rw [rowSum,isum_eq,Int.cast_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have eq := exact_quotient ((i.val:ℤ)-j.val) (by omega) (by omega)
  rw [Int.cast_mul,eq,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
    rowScale, Int.cast_mul,Int.cast_mul]
  have hg : grid n i - grid n j = (i.val:ℝ)-j.val := by unfold grid; ring
  rw [hg]
  have h := unit_pos.ne'
  simp only [div_eq_mul_inv]
  field_simp

theorem rowDiag_eq (hn : n ≤ 55) (i : Fin n) (u : ℤ) :
    (rowDiag n i.val : ℝ) * (u:ℝ) =
    (rowScale:ℝ) * ((centerLevel n - c * endWeight n i) * ((u:ℝ)/unit)) := by
  have hi := exact_quotient ((i.val:ℤ)+1) (by omega) (by omega)
  have hj := exact_quotient ((n:ℤ)-i.val) (by omega) (by omega)
  have hc : c = (centerNum:ℝ)/denominator := by norm_num [c,centerNum,denominator]
  have hL : centerLevel n = (levelNum n:ℝ)/denominator := by
    unfold centerLevel levelNum
    split <;> norm_num [L,lowerNum,denominator,tabLevel]
  rw [rowDiag,rowScale,hL,hc,endWeight]
  simp only [Int.cast_mul,Int.cast_add, Int.cast_sub,hi,hj,
    Int.cast_natCast,Int.cast_one,div_eq_mul_inv]
  have h₁ := unit_pos.ne'
  have h₂ := den_pos.ne'
  field_simp

theorem residual_re (hn : n ≤ 55) (w : Array GI) (i : Fin n) :
    ((Q n c (centerLevel n) (vector w) - 1) i).re =
      (realError w n i.val : ℝ)/rowScale := by
  rw [Pi.sub_apply,Pi.one_apply,Q_apply,Complex.sub_re,Complex.sub_re,
    Complex.re_ofReal_mul,Complex.I_mul_re,Complex.im_sum,Complex.one_re]
  simp only [vector,Complex.div_ofReal_im]
  rw [realError,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_mul,rowDiag_eq hn i,
    rowSum_eq hn w i,eq_div_iff row_pos.ne']
  ring

theorem residual_im (hn : n ≤ 55) (w : Array GI) (i : Fin n) :
    ((Q n c (centerLevel n) (vector w) - 1) i).im =
      (imagError w n i.val : ℝ)/rowScale := by
  rw [Pi.sub_apply,Pi.one_apply,Q_apply,Complex.sub_im,Complex.sub_im,
    Complex.im_ofReal_mul,Complex.I_mul_im,Complex.re_sum,Complex.one_im]
  simp only [vector,Complex.div_ofReal_re]
  rw [imagError,Int.cast_sub,Int.cast_mul,Int.cast_mul,rowDiag_eq hn i,
    rowSum_eq hn w i,eq_div_iff row_pos.ne']
  ring

theorem small_error {z : ℤ} (hz : smallError z = true) :
    |(z:ℝ)/rowScale| ≤ 1/10^27 := by
  simp only [smallError,decide_eq_true_eq] at hz
  rw [abs_div,abs_of_pos row_pos,div_le_div_iff₀ row_pos (by norm_num),
    one_mul,← abs_of_pos (show (0:ℝ)<10^27 by norm_num),← abs_mul,abs_le]
  exact_mod_cast hz

theorem row_checks (hn : 33 ≤ n) (hn' : n ≤ 55) (i : Fin n) :
    let w := seed n
    (3 * Box.S < (seedBox w[i.val]!).lo ∧ (seedBox w[i.val]!).hi < 7 * Box.S) ∧
    smallError (realError w n i.val) = true ∧ smallError (imagError w n i.val) = true := by
  have h := massTest_valid hn hn'
  simp only [massTest,Bool.and_eq_true,List.all_eq_true] at h
  have hc := h.2 _ (List.mem_range.mpr i.isLt)
  simpa only [checkMass,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc

theorem residual (hn : 33 ≤ n) (hn' : n ≤ 55) (i : Fin n) :
    ‖(Q n c (centerLevel n) (vector (seed n)) - 1) i‖ ≤ 2/10^27 := by
  obtain ⟨_,hr,hs⟩ := row_checks hn hn' i
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [residual_re hn',residual_im hn']
  linarith only [small_error hr,small_error hs]

end Approx
end WeightedHilbert.Regular
