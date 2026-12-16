import Arithmetic.RegularMomentChecked
import Arithmetic.RegularMomentEdges

/-!
# Computable C.1 formulas

The masses are indexed from zero. The endpoint unit is 1/32. A cut interval
uses a range for K itself, to be multiplied by the included length.
-/
namespace WeightedHilbert.RegularMoment
open Checked

def edgeBox (k : Nat) : Box := Box.rat (edge k) 32

def spanBox (k : Nat) : Box := (edgeBox k).hull (edgeBox (k+1))

def centerBox (k : Nat) : Box := Box.rat ((edge k : Int) + edge (k+1)) 64

def halfBox (k : Nat) : Box := Box.rat ((edge (k+1) : Int) - edge k) 64

def poolCalc (n : Nat) (bm : Array Box) (i s d : Nat) (X : Box) : Checked :=
  total (fun j =>
    if j < i ∨ i+s < j then
      wrap bm[j]! * (wrap (Box.ofInt ((j:Int)-i)) - wrap X)⁻¹ ^ d
    else 0) n

def baseCalc (n : Nat) (bm : Array Box) (i s : Nat) (X : Box) : Checked :=
  1 + poolCalc n bm i s 2 X

def slopeCalc (n : Nat) (bm : Array Box) (i s : Nat) (X : Box) : Checked :=
  2 * poolCalc n bm i s 3 X

def secondCalc (n : Nat) (bm : Array Box) (i s : Nat) (X : Box) : Checked :=
  6 * poolCalc n bm i s 4 X

def smoothCalc (small : Bool) (V M B : Checked) : Checked :=
  if small then log (V^2 + M/B) else log (1 + M/(B*V^2))

def firstCalc (small : Bool) (V M B G : Checked) : Checked :=
  if small then
    let U := M / B
    (2*V - U*(G/B)) / (V^2 + U)
  else
    let U := M / (B*V^2)
    (-(U / (1+U)) * (2/V + G/B))

def curvatureCalc (small : Bool) (V M B G H : Checked) : Checked :=
  let Z := G/B
  if small then
    let U := M/B
    let W := V^2 + U
    let D := (2*V - U*Z) / W
    (2 + U*(2*Z*Z - H/B)) / W - D*D
  else
    let U := M / (B*V^2)
    let T := U / (1+U)
    let D := 2/V + Z
    T * (2/(V^2) + Z*Z - H/B + (1-T)*D*D)

/-- Range of K at positive v for a fixed displacement threshold s. -/
def rangeCalc (n : Nat) (bm : Array Box) (i s : Nat) (X : Box) : Checked :=
  smoothCalc false (wrap X) (wrap bm[i]!) (baseCalc n bm i s X)

def rangeBox (n : Nat) (bm : Array Box) (i s : Nat) (X : Box) : Box :=
  (rangeCalc n bm i s X).box

def rangeOK (n : Nat) (bm : Array Box) (i s : Nat) (X : Box) : Bool :=
  (rangeCalc n bm i s X).ok

def zeroCalc (k : Nat) : Checked :=
  if edge k = 0 then 0 else
    let V := wrap (edgeBox k)
    2*V*(1-log V)

def linearCalc (k : Nat) : Checked :=
  if edge k = 0 then 0 else
    let V := wrap (edgeBox k)
    V^2*(1/2-log V)

def singularCalc (small dest : Bool) (k : Nat) : Checked :=
  if small then
    let U := zeroCalc (k+1) - zeroCalc k
    let V := linearCalc (k+1) - linearCalc k
    let L := wrap (edgeBox k)
    let R := wrap (edgeBox (k+1))
    if dest then (V-L*U)/(R-L) else (R*U-V)/(R-L)
  else 0

def orientCalc (dest : Bool) : Checked := if dest then 1 else -1

def smoothMomentCalc (dest : Bool) (k : Nat) (U D B : Checked) : Checked :=
  let H := wrap (halfBox k)
  U*H + B*H^3/6 + orientCalc dest * (D*H^2/3)

def momentCalc (dest : Bool) (n : Nat) (bm : Array Box) (i k : Nat) : Checked :=
  let Y := centerBox k
  let X := spanBox k
  let s := skip k
  let M := wrap bm[i]!
  let V := wrap Y
  let B := baseCalc n bm i s Y
  let G := slopeCalc n bm i s Y
  let U := smoothCalc (near k) V M B
  let D := firstCalc (near k) V M B G
  let C := curvatureCalc (near k) (wrap X) M (baseCalc n bm i s X)
    (slopeCalc n bm i s X) (secondCalc n bm i s X)
  singularCalc (near k) dest k + smoothMomentCalc dest k U D C

def leftBox (n : Nat) (bm : Array Box) (i k : Nat) : Box :=
  (momentCalc false n bm i k).box

def rightBox (n : Nat) (bm : Array Box) (i k : Nat) : Box :=
  (momentCalc true n bm i k).box

def cutCalc (n : Nat) (bm : Array Box) (i k : Nat) : Checked :=
  if edge k < 16 then 0 else rangeCalc n bm i (skip k) (spanBox k)

def cutBox (n : Nat) (bm : Array Box) (i k : Nat) : Box :=
  (cutCalc n bm i k).box

def cellOK (n : Nat) (bm : Array Box) (i k : Nat) : Bool :=
  (momentCalc false n bm i k).ok && (momentCalc true n bm i k).ok &&
    (cutCalc n bm i k).ok

end WeightedHilbert.RegularMoment
