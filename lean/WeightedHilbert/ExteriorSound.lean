import WeightedHilbert.ExteriorChecks
import WeightedHilbert.ExteriorQuotient
import WeightedHilbert.RegularEntranceBox
import WeightedHilbert.RegularMass

/-!
# Interpretation of the single interval comparison

The coordinate boxes come from the residual calculation. All signs
and endpoint comparisons here refer to real numbers.
-/
noncomputable section
open Set
namespace WeightedHilbert.Exterior

open Regular RegularEntrance

variable {n : ℕ} {v : Fin n → ℂ} {a s : ℝ}

lemma comparison_valid (hn : 33 ≤ n) (hn' : n ≤ 55) : comparison n = true := by
  interval_cases n
  · exact comparison_33
  · exact comparison_34
  · exact comparison_35
  · exact comparison_36
  · exact comparison_37
  · exact comparison_38
  · exact comparison_39
  · exact comparison_40
  · exact comparison_41
  · exact comparison_42
  · exact comparison_43
  · exact comparison_44
  · exact comparison_45
  · exact comparison_46
  · exact comparison_47
  · exact comparison_48
  · exact comparison_49
  · exact comparison_50
  · exact comparison_51
  · exact comparison_52
  · exact comparison_53
  · exact comparison_54
  · exact comparison_55

lemma coord_contains {z : ℤ} {r : ℝ} (hr : |r - (z:ℝ)/unit| ≤ 1/10^18) :
    (coord z).Contains r := by
  have h := Box.contains_rat z unit (by norm_num [unit])
  have he : (Box.rat 1 (10^18)).Contains (1/10^18) := by
    convert Box.contains_rat 1 (10^18) (by norm_num) using 1
    norm_num
  have hh := h.add (he.err_of_abs (y := r - (z:ℝ)/unit)
    (by rwa [abs_of_pos (by norm_num : (0:ℝ)<1/10^18)]))
  rwa [add_sub_cancel] at hh

lemma coords (hn : 33 ≤ n) (hn' : n ≤ 55) (ha : TestPoint a)
    (hv : Q n a (regularLevel n a) v = 1) (i : Fin n) :
    (realBox n i.val).Contains (v i).re ∧ (imagBox n i.val).Contains (v i).im := by
  have h := Q_close hn hn' ha hv i
  exact ⟨coord_contains ((Complex.abs_re_le_norm _).trans h),
    coord_contains ((Complex.abs_im_le_norm _).trans h)⟩

lemma range_contains (hs : s ∈ Icc (0:ℝ) (1/216^2)) : rangeBox.Contains s := by
  have h : (Box.rat 1 (216^2)).Contains (1/216^2) := by
    convert Box.contains_rat 1 (216^2) (by norm_num) using 1
    norm_num
  exact ⟨(Box.contains_zero.hull_left _).1.trans hs.1,
    hs.2.trans (h.hull_right (0:Box)).2⟩

lemma center_contains (n : ℕ) : (centerBox n).Contains (center n) := by
  simpa [centerBox, center] using Box.contains_rat ((n:ℤ)+1) 2 (by norm_num)

lemma shift_contains (i : Fin n) : (offset n i.val).Contains (shift i) :=
  ((Box.contains_nat i.val).add Box.contains_one).sub (center_contains n)

lemma numerator_contains (hn : 33 ≤ n) (hn' : n ≤ 55) (ha : TestPoint a)
    (hv : Q n a (regularLevel n a) v = 1) (hs : s ∈ Icc (0:ℝ) (1/216^2)) :
    (numeratorBox n).Contains (numerator v s) := by
  have hcheck := comparison_valid hn hn'
  simp only [comparison, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hcheck
  have hz (i : Fin n) : (zBox n i.val).Contains (shift i^2*s) :=
    ((shift_contains i).pow 2).mul (range_contains hs)
  have hq (i : Fin n) : (qBox n i.val).Contains (q i s) :=
    (Box.contains_one.sub (hz i)).inv (Or.inr (hcheck.1 i.val i.isLt))
  have hr (i : Fin n) := (coords hn hn' ha hv i).1
  have hi (i : Fin n) := (coords hn hn' ha hv i).2
  have h₃ : (3 : Box).Contains 3 := by simpa using Box.contains_nat 3
  have hA : (aBox n).Contains (A v s) := total_fin (fun i => (hr i).mul (hq i))
  have hB : (bBox n).Contains (B v s) := total_fin (fun i =>
    ((shift_contains i).mul (hi i)).mul (hq i))
  have hU : (wBox n).Contains (U v s) := total_fin (fun i =>
    ((shift_contains i).mul (hi i)).mul ((hq i).pow 2))
  have hE : (eBox n).Contains (E v) := by
    rw [E, Complex.re_sum]
    exact total_fin hr
  have hJ : (jBox n).Contains (J v s) := total_fin (fun i =>
    ((((shift_contains i).pow 2).mul (hr i)).mul (h₃.sub (hz i))).mul ((hq i).pow 2))
  exact (hJ.sub ((hE.add ((range_contains hs).mul hJ)).mul hB)).add ((two.mul hU).mul hA)

lemma margin_contains (hn : 33 ≤ n) (hn' : n ≤ 55) (ha : TestPoint a)
    (hv : Q n a (regularLevel n a) v = 1) (hs : s ∈ Icc (0:ℝ) (1/216^2)) :
    (marginBox n).Contains (241/250 * ((n:ℝ)+1) * (center n^2+M v) -
      (numerator v s + 1/108*M v^2)) := by
  have hm := massTotal_contains (Q_masses hn hn' ha hv)
  have ha₀ : (Box.rat 241 250).Contains (241/250) := by
    simpa using Box.contains_rat 241 250 (by norm_num)
  have hc : (Box.rat 1 108).Contains (1/108) := by
    simpa using Box.contains_rat 1 108 (by norm_num)
  exact ((ha₀.mul ((Box.contains_nat n).add Box.contains_one)).mul
    (((center_contains n).pow 2).add hm)).sub
      ((numerator_contains hn hn' ha hv hs).add (hc.mul (hm.pow 2)))

lemma parameter_lower (ha : TestPoint a) : 241/250 ≤ a := by
  have hl := (abs_lt.mp ha.location).1
  unfold Pencil.c at hl
  linarith only [hl]

theorem checked (hn : 33 ≤ n) (hn' : n ≤ 55) (ha : TestPoint a)
    (hv : Q n a (regularLevel n a) v = 1) (hs : s ∈ Icc (0:ℝ) (1/216^2)) :
    numerator v s + 1/108*M v^2 < a*((n:ℝ)+1)*(center n ^ 2 + M v) - 500 := by
  have ht := margin_contains hn hn' ha hv hs
  have hcheck := comparison_valid hn hn'
  simp only [comparison, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  have he : Box.val (500*Box.S) = 500 := by
    rw [Box.val, Int.cast_mul, Int.cast_ofNat, mul_div_cancel_right₀ _ Box.real_S_pos.ne']
  have hl := he.symm.trans_lt ((Box.val_mono hcheck.2).trans_le ht.1)
  have hm : 0 ≤ M v := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (parameter_lower ha)
    (show 0 ≤ (n:ℝ)+1 by positivity)) (show 0 ≤ center n^2+M v by positivity)
  linarith only [hl, hw]

end WeightedHilbert.Exterior

