import WeightedHilbert.BearingBandBoxes

namespace WeightedHilbert.Bearing.Band.Check

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option Elab.async false

theorem signs42 : check 42 = true := by decide +kernel
theorem signs43 : check 43 = true := by decide +kernel

end WeightedHilbert.Bearing.Band.Check
