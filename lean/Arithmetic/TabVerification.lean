import Arithmetic.TabDecode
import Arithmetic.TabLayoutData
import Arithmetic.TabPolynomialCheck

/-!
# The ordinary-string calculation

The four tests use a single decoded table. The cache holds the step
masses. It is created once for the whole traversal.
-/
namespace WeightedHilbert.Tab.Data

def verifyLayout (s : Steps) (d : Layout) (Y : List Rat) : Bool :=
  let c := s.cache
  let J := c.J d.rev
  s.check d && s.spans Y && d12Check d (J 1) && d4Check d.toD4Input Y J

def verifyInputs (d : Inputs) : Bool :=
  let s := d.steps
  let a := s.A
  let b := s.C
  verifyLayout s (d.layout a b) d.Y

def verify (f : Files) : Bool := verifyInputs (decode f)

end WeightedHilbert.Tab.Data
