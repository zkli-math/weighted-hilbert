import WeightedHilbert.RateLower
import WeightedHilbert.RateUpper
import WeightedHilbert.RateTravelBlocks

/-!
# The fourth power of the logarithm

The lower construction is independent of both long computations.
Only the strict upper estimate needs the two Boolean tests.
-/
noncomputable section
namespace WeightedHilbert.Rate

theorem rate_of_checks {m : ℕ} {f : Tab.Data.Files}
    (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      c / Real.log N ^ 4 ≤ answer - finiteConstant N ∧
      answer - finiteConstant N ≤ C / Real.log N ^ 4 := by
  obtain ⟨c,hc,hu⟩ := finite_upper_of_checks hr ht
  obtain ⟨C,hC,hl⟩ := finite_lower
  refine ⟨c,C,hc,hC,fun N hN => ⟨?_,hl N hN⟩⟩
  rw [le_sub_comm]
  apply csSup_le (nonempty_ratios hN)
  rintro _ ⟨x,b,u,hx,hb,h,rfl⟩
  exact le_sub_comm.mp (hu hN le_rfl hx hb u h)

end WeightedHilbert.Rate
