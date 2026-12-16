import WeightedHilbert.Crossing
import WeightedHilbert.Pencil

/-!
# The sharp lower bound

This file is independent of every part of the upper bound and of Python.
The six comparisons used in Section 4 have Lean proofs.
-/

noncomputable section
open Set
namespace WeightedHilbert

theorem crossing_exists : ∃ a : ℝ, Crossing a answer := by
  obtain ⟨a, μ, h⟩ := Pencil.crossing_of_six Pencil.six
  exact ⟨a, h.eq_answer ▸ h⟩

/-- The unique minimizer and the two active curves. -/
theorem minimax :
    ∃! a : ℝ, 0 < a ∧ envelope a = answer := by
  obtain ⟨a,h⟩ := crossing_exists
  refine ⟨a,⟨h.pos,h.at_min⟩,?_⟩
  rintro t ⟨ht,ht'⟩
  exact h.parameter ht (envelope_bound_iff.mp ht'.le)

theorem answer_digits : Pencil.L < answer ∧ answer < Pencil.L + Pencil.ε := by
  obtain ⟨_,h⟩ := crossing_exists
  exact h.digits

theorem answer_decimal :
    (315811334913780376569 : ℝ) / 10^20 < answer ∧
      answer < 315811334913780376570 / 10^20 := by
  obtain ⟨_,h⟩ := crossing_exists
  exact h.decimal

/-- The lower half of Theorem 1.2 for the precise weighted problem. -/
theorem lower_bound {c : ℝ} (hc : Works c) : answer ≤ c := by
  obtain ⟨_,h⟩ := crossing_exists
  exact h.lower hc

theorem decimal_lower_bound {c : ℝ} (hc : Works c) :
    (315811334913780376569 : ℝ) / 10^20 < c :=
  answer_decimal.1.trans_le (lower_bound hc)

/-- A genuine finite counterexample exists to any proposed smaller bound. -/
theorem counterexample {c : ℝ} (hc : c < answer) :
    ∃ (I : Type) (_ : Fintype I) (x b : I → ℝ) (u : I → ℂ),
      Nearest x b ∧ c * W b u < ‖hilbertSum x u‖ := by
  by_contra h
  apply hc.not_ge
  apply lower_bound
  intro I inst x b hb u
  rw [← norm_hilbertSum]
  exact le_of_not_gt fun hgt => h ⟨I,inst,x,b,u,hb,hgt⟩

/-- This includes both the classical constant and the decimal 3.1581. -/
theorem counterexample_decimal :
    ∃ (I : Type) (_ : Fintype I) (x b : I → ℝ) (u : I → ℂ),
      Nearest x b ∧ ((315811334913780376569 : ℝ) / 10^20) * W b u < ‖hilbertSum x u‖ :=
  counterexample answer_decimal.1

end WeightedHilbert
