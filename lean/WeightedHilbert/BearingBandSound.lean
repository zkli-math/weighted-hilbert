import WeightedHilbert.BearingBandRotation
import WeightedHilbert.BearingBandChecks

/-!
# Every pair in either model has negative signed contribution

The upper bounds for the determinants hold separately, not just
after summation. The two final tests sum the first diagonal and all
the diagonals respectively.
-/
noncomputable section
open ComplexConjugate Finset
namespace WeightedHilbert.Bearing.Band.Check
open RegularEntrance

variable {n : ℕ} {a μ : ℝ}

theorem valid (hn : n = 42 ∨ n = 43) : check n = true := by
  rcases hn with rfl|rfl
  · exact signs42
  · exact signs43

lemma encloses (hc : Crossing a μ) (hn : n = 42 ∨ n = 43) (i : Fin n) :
    (coeff n i.val).Holds (target a i) := by
  have h := valid hn
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  obtain ⟨hl,hu⟩ := h.1.1.1 i.val i.isLt
  exact coeff_correct hc hn i hl hu

lemma negative (hc : Crossing a μ) (hn : n = 42 ∨ n = 43) {i j : Fin n} (hij : i < j) :
    (conj (target a i) * target a j).im < 0 := by
  have h := valid hn
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  have he := h.1.1.2 i.val i.isLt j.val j.isLt hij
  exact lt_of_le_of_lt ((encloses hc hn i).det (encloses hc hn j)).2
    (Box.val_lt_zero.mpr he)

lemma term_ok (hc : Crossing a μ) (hn : n = 42 ∨ n = 43) (K : ℕ) (i j : Fin n) :
    (termBox n K i.val j.val).Contains (term (grid n) (target a) K i j) := by
  unfold termBox term
  by_cases h : i < j ∧ j.val ≤ i.val + K
  · have ht : i.val < j.val ∧ j.val ≤ i.val + K := h
    rw [if_pos h,if_pos ht]
    have hq := Box.contains_rat 2 ((j.val:Int)-(i.val:Int)) (by omega)
    push_cast at hq
    have hu := ((encloses hc hn i).det (encloses hc hn j)).mul hq
    rw [grid,grid,add_sub_add_right_eq_sub, mul_comm 2, mul_div_assoc]
    exact hu
  · have ht : ¬(i.val < j.val ∧ j.val ≤ i.val + K) := h
    rw [if_neg h,if_neg ht]
    exact Box.contains_zero

lemma sum_ok (hc : Crossing a μ) (hn : n = 42 ∨ n = 43) (K : ℕ) :
    (sumBox n K).Contains (partialSum (grid n) (target a) K) :=
  total_fin fun i => total_fin fun j => term_ok hc hn K i j

lemma total_ok (hc : Crossing a μ) (hn : n = 42 ∨ n = 43) :
    (totalBox n).Contains (Mixture.total n a) := by
  refine total_fin fun i => ?_
  obtain ⟨hr,hi⟩ := seed_correct hc hn i
  rw [mass,Complex.normSq_apply]
  exact (hr.mul hr).add (hi.mul hi)

lemma interval (hc : Crossing a μ) (hn : n = 42 ∨ n = 43) {K : ℕ} {l r : ℤ}
    (h : bounds n K l r = true) :
    (l:ℝ) / 100000000000000 < value n a K ∧ value n a K < (r:ℝ) / 100000000000000 := by
  simp only [bounds,Bool.and_eq_true,decide_eq_true_eq] at h
  have hf (b : ℤ) : (Box.rat b 100000000000000).Contains ((b:ℝ)/100000000000000) := by
    convert Box.contains_rat b 100000000000000 (by norm_num) using 1
  have he (b) := (sum_ok hc hn K).sub ((hf b).mul (total_ok hc hn))
  unfold value
  rw [lt_div_iff₀ (Mixture.total_pos hn hc.test),div_lt_iff₀ (Mixture.total_pos hn hc.test)]
  exact ⟨sub_pos.mp (lt_of_lt_of_le (Box.val_pos.mpr h.1) (he l).1),
    sub_neg.mp (lt_of_le_of_lt (he r).2 (Box.val_lt_zero.mpr h.2))⟩

end WeightedHilbert.Bearing.Band.Check
