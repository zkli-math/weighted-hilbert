import WeightedHilbert.CellIdentity
import WeightedHilbert.CellCheck42
import WeightedHilbert.CellCheck43

/-!
# Sign changes on all the parameter intervals of Appendix A

The paper checks the endpoints by elimination. Here we use the same
intervals and verify a single family of inequalities for each length.
See docs/cells.md for the integer check and its relation to the paper.
-/
noncomputable section
namespace WeightedHilbert.Algebraic

theorem signs {n s : ℕ} (hn : n = 42 ∨ n = 43) (hs : s ∈ cells n)
    {X : ℝ} (hX : X ∈ Set.Icc (31581133/10000000) (31581134/10000000)) :
    (residual n ((s:ℝ)/1000) X).det.re *
      (residual n (((s:ℝ)+1)/1000) X).det.re < 0 := by
  rcases hn with rfl | rfl
  · exact Cells.signs_of_rows Cells.ok42 (.inl rfl) hs hX
  · exact Cells.signs_of_rows Cells.ok43 (.inr rfl) hs hX

end WeightedHilbert.Algebraic
