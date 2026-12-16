import Arithmetic.RegularMomentData
import Arithmetic.BoxDotData

/-!
# Executable kernel and moment weights for Appendix C.3

Cell endpoints are rational. The first two components multiply the linear moments.
The third component multiplies the range of K on a cut cell.
-/
namespace WeightedHilbert.RegularGrid

open Box (Triple)

def boxQ (q : Rat) : Box := Box.rat q.num q.den
def spanQ (l r : Rat) : Box := (boxQ l).hull (boxQ r)
def pointQ (k : Nat) : Rat := (RegularMoment.edge k : Rat) / 32

def kerQ (der : Bool) (z : Rat) : Rat :=
  if der then (1-z)/(1+z)^3 else 1/(1+z)^2

def rangeKer (der : Bool) (l r : Rat) : Box :=
  let u := spanQ (kerQ der l) (kerQ der r)
  if der ∧ l ≤ 2 ∧ 2 ≤ r then u.hull (boxQ (kerQ der 2)) else u

def errorQ (der : Bool) (d Y a b : Rat) : Rat :=
  let M := if der then 6 * (3+max d (-d))/(1+d)^5 else 6/(1+d)^4
  ((b-a)*Y)^2 / 8 * M

def chordVec (der : Bool) (u : Box) (L H a b d Y : Rat) : Triple :=
  let e := (boxQ (errorQ der d Y a b)).err
  ⟨rangeKer der (L*a) (H*a) + e + u, rangeKer der (L*b) (H*b) + e + u, 0⟩

/-- Shift the signed forward kernel up by one. The same moments are
subtracted after summing. -/
def outwardVec (der : Bool) (l r : Rat) (k : Nat) : Triple :=
  let a := pointQ k
  chordVec der (if der then 1 else 0) l r a (pointQ (k+1)) (l*a) r

def widthQ (a b y : Rat) : Rat :=
  if y = 0 then b-a else max (min b (1/(2*y))-a) 0

def inwardVec (der : Bool) (l r : Rat) (k : Nat) : Triple :=
  let a := pointQ k
  let b := pointQ (k+1)
  if r*b ≤ 1/2 then chordVec der 0 (-r) (-l) a b (-r*b) r
  else if 1/2 ≤ l*a then ⟨0,0,0⟩
  else
    let w := spanQ (widthQ a b r) (widthQ a b l)
    ⟨0,0,w * rangeKer der (-(1/2)) (-l*a)⟩

def cutOK (l r : Rat) (k : Nat) : Bool :=
  decide (r*pointQ (k+1) ≤ 1/2 ∨ 1/2 ≤ l*pointQ k ∨ 16 ≤ RegularMoment.edge k)

def inBandQ (a b : Rat) : Bool := decide ((3/8 ≤ a ∧ b ≤ 1/2) ∨ (25/32 ≤ a ∧ b ≤ 16))

def saveQ (back : Bool) (l r : Rat) (k : Nat) : Rat :=
  let a := pointQ k
  let b := pointQ (k+1)
  if inBandQ a b then
    if back then
      if r*b ≤ 1/2 then 1/(1-15/16*l*a)^2 else 0
    else 1/(max 1 b)^2
  else 0

def saveVec (back : Bool) (l r : Rat) (k : Nat) : Triple :=
  let q := boxQ (saveQ back l r k)
  ⟨q,q,0⟩

def shiftVec (_ : Nat) : Triple := ⟨1,1,0⟩

def positivePart (b : Box) : Box := ⟨max 0 b.lo,max 0 b.hi⟩

def momentVec (n : Nat) (bm : Array Box) (i k : Nat) : Triple :=
  ⟨positivePart (RegularMoment.leftBox n bm i k), positivePart (RegularMoment.rightBox n bm i k),
    positivePart (RegularMoment.cutBox n bm i k)⟩

def vGrid : Array Nat := Array.range 608

def vec (f : Nat → Triple) : Array Triple := vGrid.map f

abbrev Packed := Array Nat × Array Nat

structure Prepared where
  values : Packed
  ok : Bool
  deriving Inhabited

def prepare (f : Nat → Triple) : Prepared :=
  let A := vec f
  ⟨Box.pack A, A.all Triple.valid⟩

def product (A B : Prepared) : Box := Box.packedDot A.values B.values

end WeightedHilbert.RegularGrid
