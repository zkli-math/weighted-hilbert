import Arithmetic.TabEnds
import Arithmetic.TabLineQData
import Arithmetic.Box

/-!
# Coefficients for the regular entrance calculation
-/
namespace WeightedHilbert.Regular

def DBox : Box :=
  (Box.rat 6060095720289551844 (10^18)).hull (Box.rat 6060095720289551845 (10^18))

def limitOne : Box := Box.rat 71072715801306 (10^13)

def amount (q : Rat) : Box := Box.rat q.num q.den

def den (l : Rat) : Rat := 1-(1-3/16)*l
def arg (l : Rat) : Rat := (3/16)*l/den l

def lineOne : Rat → Rat := Tab.lineQ Tab.Data.X Tab.Data.Z1.toList

def leastKnot (f : Rat → Rat) (a b u : Rat) : List Rat → Rat
  | [] => u
  | x::xs =>
    let v := leastKnot f a b u xs
    if a ≤ x ∧ x ≤ b then min (f x) v else v

def leastValue (a b : Rat) : Rat :=
  leastKnot lineOne a b (min (lineOne a) (lineOne b)) Tab.Data.X

def entrance (l r : Rat) : Box :=
  amount (leastValue (arg l) (arg r) / den l)

end WeightedHilbert.Regular
