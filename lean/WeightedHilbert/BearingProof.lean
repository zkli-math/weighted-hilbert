import WeightedHilbert.BearingArg
import WeightedHilbert.BearingInter
import WeightedHilbert.BearingPolar
import WeightedHilbert.BearingMixed
import WeightedHilbert.BearingFill
import WeightedHilbert.BearingReduced

/-!
# Complex coefficients near equality

The two numerical hypotheses are exactly the same as those of the
optimal bound in the main article. The phase identity, the prices
and the estimate on the uncovered set use no further numerical tests.
-/
namespace WeightedHilbert.Bearing

theorem cover_of_crossing {a μ : ℝ} (hc : Crossing a μ) : Cover a μ := by
  obtain ⟨_,hs⟩ := scalarPrices_of_crossing hc
  obtain ⟨_,hm⟩ := mixedPrices_of_scalar hc hs
  exact cover hc hs hm

theorem phases_of_checks {m : ℕ} {f : Tab.Data.Files} {a μ : ℝ}
    (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (hc : Crossing a μ) : PhaseEstimate a μ :=
  phase_of_reduced hr ht hc
    (reduce argumentLaw hc (cover_of_crossing hc) (interaction hr ht hc))

end WeightedHilbert.Bearing
