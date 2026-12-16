import WeightedHilbert.LogIntegral
import WeightedHilbert.PhaseEnergy

/-!
# Phase maximum and entropy identity

The Section 2 results are assembled here without analytic hypotheses.
-/
namespace WeightedHilbert

/-- Maximizing phases exist, including for zero masses. -/
theorem phaseMaximum : PhaseMaximum := Phase.phaseMaximum

/-- The site integral at a maximizing vector. -/
theorem siteLaw : SiteLaw := Phase.siteLaw normalizedLog

/-- The background integral at a maximizing vector. -/
theorem backgroundLaw : BackgroundLaw := Phase.backgroundLaw normalizedLog

/-- The entropy integral equals the maximum over phases. -/
theorem phaseIdentity : PhaseIdentity := Phase.phaseIdentity normalizedLog

end WeightedHilbert
