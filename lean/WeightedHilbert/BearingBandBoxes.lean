import WeightedHilbert.ExteriorInterval

/-!
# Rounding the angular correction

Use exp(i x/2^60) = 1+i x/2^60 + O(2^-116) for |x| ≤ 4, then
square the enclosing rectangles sixty times. All endpoints in this
file are integers in units of 2^-120. The proof of inclusion is separate.
-/
namespace WeightedHilbert.Bearing.Band.Check
open Exterior RegularEntrance

structure Rect where
  r : Box
  s : Box

def product (x y : Rect) : Rect :=
  ⟨x.r*y.r - x.s*y.s, x.r*y.s + x.s*y.r⟩

def determinant (x y : Rect) := x.r*y.s - x.s*y.r

def step : Nat → Rect → Rect
  | 0, z => z
  | j+1, z => step j (product z z)

def parameter : Box :=
  Box.rat 9644941894941220982833938745136211430401 (10^40) + (Box.rat 1 (10^35)).err

def angleBox (n i : Nat) : Box :=
  -parameter * Box.logRatio ((i:Int)+1) ((n:Int)-(i:Int))

def rotation (x : Box) : Rect :=
  let e := (Box.rat 1 (2^116)).err
  step 60 ⟨1+e,x*Box.rat 1 (2^60)+e⟩

def coeff (n i : Nat) :=
  product ⟨realBox n i,imagBox n i⟩ (rotation (angleBox n i))

def termBox (n K i j : Nat) :=
  if i < j ∧ j ≤ i + K then
    determinant (coeff n i) (coeff n j) * Box.rat 2 ((j:Int)-(i:Int))
  else 0

def sumBox (n K : Nat) := total n (fun i => total n (termBox n K i))

def totalBox (n : Nat) := total n (fun i =>
  realBox n i * realBox n i + imagBox n i * imagBox n i)

def bounds (n K : Nat) (a b : Int) : Bool :=
  let s := sumBox n K
  let m := totalBox n
  decide (0 < (s - Box.rat a 100000000000000 * m).lo) &&
    decide ((s - Box.rat b 100000000000000 * m).hi < 0)

def check (n : Nat) : Bool :=
  let indices := List.range n
  indices.all (fun i =>
    decide (-(4 * Box.S) ≤ (angleBox n i).lo) &&
    decide ((angleBox n i).hi ≤ 4 * Box.S)) &&
  indices.all (fun i => indices.all (fun j =>
    decide (i < j → (determinant (coeff n i) (coeff n j)).hi < 0))) &&
  bounds n 1 (-4400000000000) (-4200000000000) &&
  (if n == 42 then bounds n 42 (-62847217794053) (-62847217794051) else bounds n 42 (-62629832412760) (-62629832412758))

end WeightedHilbert.Bearing.Band.Check
