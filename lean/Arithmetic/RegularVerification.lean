import Arithmetic.RegularMassData
import Arithmetic.RegularMomentCache
import Arithmetic.RegularGridSweepData
import Arithmetic.RegularEntranceData

/-!
# The regular-string calculation

The parameter grid and kernel bounds are shared by all lengths.
For each length we compute, check, and reuse a single table of moments.
-/
namespace WeightedHilbert.Regular
open RegularGrid

/-- The separate small-argument calculation uses direct kernel reduction in
ExteriorChecks. This Boolean evaluation covers the integral estimates. -/
def checkLength (G : Array Panel) (n : Nat) : Bool :=
  let bm := massBoxes n
  let z := RegularMoment.produce n bm
  z.2 && c3Check G n bm z.1

def verify (m : Nat) : Bool :=
  let Y := mesh m
  let G := precompute Y
  setupOK Y G && (List.range' 33 23).all (checkLength G)

end WeightedHilbert.Regular
