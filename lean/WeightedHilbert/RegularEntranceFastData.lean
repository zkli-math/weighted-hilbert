import Arithmetic.RegularEntranceData

/-!
# The single comparison in the secondary entrance check

Only the moments are needed, so the same data can be used by both
finite tests. The symmetric error box encloses the absolute value.
-/
namespace WeightedHilbert.RegularEntrance

def scoreSite (n i : Nat) (t : Numbers) : Box :=
  let c := Box.rat ((n:Int)-1) 2
  let w := (i : Box)-c
  ((c+1)^2 - Box.rat 303 100 * w^2)*t.B - Box.rat 311 100 * (w*t.C).err

def scoreBox (n : Nat) (M : Box) (r : Array Numbers) : Box :=
  total n (fun i => scoreSite n i r[i]!) - Box.rat 38 1000 * M^2

def fastCheck (n : Nat) (bm : Array Box) (L R : Nat → Nat → Box) : Bool :=
  decide (500*Box.S < (scoreBox n (massTotal n bm) (numbers n bm L R)).lo)

end WeightedHilbert.RegularEntrance
