import WeightedHilbert.BearingBandSound
/-!
# Signs and bounds independent of the width

On the two model progressions every off-diagonal term has the same
strict sign. Hence it suffices to enclose two sums for each row.
-/
noncomputable section
open Finset ComplexConjugate
namespace WeightedHilbert.Bearing.Band

variable {n K J : ℕ} {a μ : ℝ}

lemma first (hc : Crossing a μ) (hn : n = 42 ∨ n = 43) :
    -0.044 < value n a 1 ∧ value n a 1 < -0.042 := by
  have h := Check.valid hn
  simp only [Check.check,Bool.and_eq_true] at h
  have hi := Check.interval hc hn h.1.2
  norm_num at hi ⊢
  exact hi

lemma all42 (hc : Crossing a μ) : -0.62847217794053 < value 42 a 42 ∧ value 42 a 42 < -0.62847217794051 := by
  have h := Check.signs42
  rw [Check.check,Bool.and_eq_true] at h
  have hh : Check.bounds 42 42 (-62847217794053) (-62847217794051) = true := h.2
  have he := Check.interval hc (Or.inl rfl) hh
  norm_num at he ⊢
  exact he

lemma all43 (hc : Crossing a μ) : -0.62629832412760 < value 43 a 42 ∧ value 43 a 42 < -0.62629832412758 := by
  have h := Check.signs43
  rw [Check.check,Bool.and_eq_true] at h
  have hh : Check.bounds 43 42 (-62629832412760) (-62629832412758) = true := h.2
  have he := Check.interval hc (Or.inr rfl) hh
  norm_num at he ⊢
  exact he

lemma complete (hn : n = 42 ∨ n = 43) (hK : 42 ≤ K) (a : ℝ) :
    value n a K = value n a 42 := by
  unfold value partialSum term
  apply congrArg (· / Mixture.total n a)
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [show j.val ≤ i.val+K by omega, show j.val ≤ i.val+42 by omega]

lemma antitone (hc : Crossing a μ) (hn : n = 42 ∨ n = 43) (h : J ≤ K) :
    value n a K ≤ value n a J := by
  refine div_le_div_of_nonneg_right ?_ (Mixture.total_pos hn hc.test).le
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  unfold term
  split_ifs with hk hj hj
  · exact le_rfl
  · exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Check.negative hc hn hk.1).le)
      (sub_nonneg.mpr (Regular.grid_order n hk.1).le)
  · exact (hk ⟨hj.1,by omega⟩).elim
  · exact le_rfl

theorem negative_sums (hc : Crossing a μ) (hn : n = 42 ∨ n = 43) (hK : 1 ≤ K) :
    -0.629 < value n a K ∧ value n a K < -0.042 := by
  refine ⟨?_,lt_of_le_of_lt (antitone hc hn hK) (first hc hn).2⟩
  have he : -0.629 < value n a 42 := by
    rcases hn with rfl|rfl
    · linarith only [(all42 hc).1]
    · linarith only [(all43 hc).1]
  rcases le_total K 42 with h|h
  · exact he.trans_le (antitone hc hn h)
  rwa [complete hn h]

end WeightedHilbert.Bearing.Band
