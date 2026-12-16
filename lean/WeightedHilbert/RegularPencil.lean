import Mathlib.Tactic.IntervalCases
import WeightedHilbert.Levels
import WeightedHilbert.RegularPencilModel
import WeightedHilbert.RegularPencilChecksA
import WeightedHilbert.RegularPencilChecksB
import WeightedHilbert.RegularPencilChecksC

/-!
# Coercivity and the strict noncritical comparisons for regular strings

The test parameter lies below a, so increasing the parameter only decreases
the rank-one term. The increase in the diagonal term is absorbed by the slack
between the trial level and the smaller of the two final levels.
-/
noncomputable section
namespace WeightedHilbert.Regular

variable {n : ℕ} {a : ℝ}

theorem regular_tests (hn : 33 ≤ n) (hn' : n ≤ 55) : finiteTest n := by
  interval_cases n
  · exact finiteTest_33
  · exact finiteTest_34
  · exact finiteTest_35
  · exact finiteTest_36
  · exact finiteTest_37
  · exact finiteTest_38
  · exact finiteTest_39
  · exact finiteTest_40
  · exact finiteTest_41
  · exact finiteTest_42
  · exact finiteTest_43
  · exact finiteTest_44
  · exact finiteTest_45
  · exact finiteTest_46
  · exact finiteTest_47
  · exact finiteTest_48
  · exact finiteTest_49
  · exact finiteTest_50
  · exact finiteTest_51
  · exact finiteTest_52
  · exact finiteTest_53
  · exact finiteTest_54
  · exact finiteTest_55

private theorem trial_pos : 0 < trial := by
  norm_num [trial, testParam, testDen]

private theorem trial_gap (h : TestPoint a) :
    trial ≤ a ∧ a - trial ≤ 1/10^8 ∧ level + 1/10^6 + 2/10^8 ≤ tabLevel := by
  have h₁ : trial ≤ Pencil.c - 1/10^35 := by
    norm_num [trial, testParam, testDen, Pencil.c]
  have h₂ : Pencil.c + 1/10^35 ≤ trial + 1/10^8 := by
    norm_num [trial, testParam, testDen, Pencil.c]
  have h₃ : level + 1/10^6 + 2/10^8 ≤ tabLevel := by
    norm_num [level, testLevel, testDen, tabLevel]
  obtain ⟨hl,hu⟩ := abs_lt.mp h.location
  exact ⟨by linarith only [h₁,hl], by linarith only [h₂,hu], h₃⟩

private theorem diag_le (u : Fin n → ℂ) :
    diag n u ≤ 2 * ∑ i, mass u i := by
  unfold diag
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (mass_nonneg u i)
  have h₁ : (1:ℝ) ≤ i.val + 1 := by simp
  have h₂ : (1:ℝ) ≤ n - (i.val : ℝ) := by
    have hi : (i.val : ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    linarith
  have le (b : ℝ) (hb : 1 ≤ b) : 1/b ≤ 1 :=
    (div_le_iff₀ (by linarith : 0 < b)).mpr (by linarith)
  unfold endWeight
  linarith only [le _ h₁, le _ h₂]

private theorem rank_nonneg (n : ℕ) (ha : 0 < a) : 0 ≤ rankWeight n a := by
  unfold rankWeight
  split
  · exact le_rfl
  · positivity

private theorem rank_mono (n : ℕ) (ha : trial ≤ a) :
    rankWeight n a ≤ rankWeight n trial := by
  unfold rankWeight
  split
  · exact le_rfl
  · exact one_div_le_one_div_of_le (mul_pos trial_pos (by positivity))
      (mul_le_mul_of_nonneg_right ha (by positivity))

theorem shifted_bound (hn : 33 ≤ n) (hn' : n ≤ 55) (h : TestPoint a)
    (u : Fin n → ℂ) (hu : u ≠ 0) :
    H (grid n) u + a * diag n u + rankWeight n a * Complex.normSq (∑ i, u i) +
      (1/10^6) * (∑ i, mass u i) < regularLevel n a * ∑ i, mass u i := by
  have hb := trial_bound (by omega : 0 < n) hn' (regular_tests hn hn') u hu
  obtain ⟨ha,hd,hμ⟩ := trial_gap h
  have hs := (mass_sum_pos hu).le
  have h₁ := (mul_le_mul_of_nonneg_left (diag_le u) (sub_nonneg.mpr ha)).trans
    (mul_le_mul_of_nonneg_right hd (mul_nonneg (by norm_num) hs))
  have h₂ := mul_le_mul_of_nonneg_right (rank_mono n ha)
    (Complex.normSq_nonneg (∑ i, u i))
  have h₃ := mul_le_mul_of_nonneg_right (hμ.trans (h.le_level n)) hs
  linarith only [hb,h₁,h₂,h₃]

/-- Uniform quantitative positivity of Q for all regular lengths. -/
theorem coercive {n : ℕ} (hn : 33 ≤ n) (hn' : n ≤ 55) {a : ℝ} (h : TestPoint a)
    (u : Fin n → ℂ) :
    H (grid n) u + (1/10^6) * (∑ i, mass u i) ≤
      ∑ i, (regularLevel n a - a * endWeight n i) * mass u i := by
  by_cases hu : u = 0
  · simp [hu]
  have hb := shifted_bound hn hn' h u hu
  have hr := mul_nonneg (rank_nonneg n h.pos) (Complex.normSq_nonneg (∑ i, u i))
  have he : (∑ i, (regularLevel n a - a * endWeight n i) * mass u i) =
      regularLevel n a * (∑ i, mass u i) - a * diag n u := by
    simp only [diag, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [he]
  linarith only [hb,hr]

/-- For a regular noncritical length, the full model stays strictly below the smaller level. -/
theorem strict_level {n : ℕ} (hn : 33 ≤ n) (hn' : n ≤ 55) (h42 : n ≠ 42) (h43 : n ≠ 43)
    {a : ℝ} (h : TestPoint a) : Pencil.Strict n a (regularLevel n a) := by
  intro u hu
  have hb := shifted_bound hn hn' h u hu
  rw [rankWeight, if_neg (not_or.mpr ⟨h42,h43⟩), one_div, inv_mul_eq_div] at hb
  unfold model
  exact lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (mass_sum_pos hu).le)) hb

end WeightedHilbert.Regular
