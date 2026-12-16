import Arithmetic.RegularGridRowsData

/-!
# The two regular integrals and the savings bound

These formulas use the cached moments and kernel vectors. Errors are
rounded outwards at the fixed precision of Box.
-/
namespace WeightedHilbert.RegularGrid

def shift (A : Prepared) : Box := product unitShift A

def shifts (C : Array Prepared) : Array Box := C.map shift

def saved (S A : Prepared) : Box := boxQ (5/2) * product S A

def tailQ (der : Bool) : Rat := (if der then 13 else 5) / 2^18

def truncated (der : Bool) (F B A R : Prepared) (s : Box) : Box :=
  let u := product F A + product B R
  if der then u - s else u

def boundTotal (der : Bool) (F B A R : Prepared) (s M : Box) : Box :=
  truncated der F B A R s + (boxQ (tailQ der) * M).err

def edgeBox (l r : Rat) : Box := spanQ (1/(2*r)) (1/(2*l))

def displacement (r : Rat) : Nat := (1/r).floor.toNat

/-- Compute the range and its domain checks together. The moving
endpoint may cross a pole of a later term only at a cell boundary. -/
def edgeChecked (n : Nat) (bm : Array Box) (j : Nat) (l r : Rat) : Box × Bool :=
  if l = 0 then ((8 * bm[j]! * boxQ r).err, true) else
    let X := edgeBox l r
    let s := displacement r
    let Y := RegularMoment.rangeCalc n bm j s X
    (4 * X * Y.box, decide ((s:Rat) ≤ 1/r ∧ (n ≤ s+1 ∨ 1/l ≤ (s:Rat)+1)) && Y.ok)

def edgeOK (n : Nat) (bm : Array Box) (j : Nat) (l r : Rat) : Bool :=
  (edgeChecked n bm j l r).2

def edgeTerm (n : Nat) (bm : Array Box) (j : Nat) (l r : Rat) : Box :=
  (edgeChecked n bm j l r).1

structure Integrals where
  J : Box
  E : Box
  save : Box
  ok : Bool
  deriving Inhabited, Repr

def integrals (n : Nat) (bm : Array Box) (i : Nat) (l r : Rat)
    (C : Array Prepared) (S : Array Box) (V : Kernels) : Integrals :=
  let j := n-(i+1)
  let A := C[i]!
  let R := C[j]!
  let s := S[i]!
  let M := bm[i]!
  let J := boundTotal false V.Jf V.Jb A R s M
  let edge := edgeChecked n bm j l r
  let E := boundTotal true V.Ef V.Eb A R s M - edge.1
  ⟨J,E,saved V.saving R,edge.2⟩

end WeightedHilbert.RegularGrid
