import Init

/-!
# Integer elimination for the finite model

The entries are Gaussian integers. Only the leading square block of the indicated
size is used. Eliminating the last variable first keeps the indices of all
remaining entries fixed.
-/
namespace WeightedHilbert.Pencil

abbrev GI := Int × Int
abbrev Table := Nat → Nat → GI

/-- The form at parameter x/q and level z/q, scaled by (n+1)xqm.
Here m is divisible by the positive integers up to n. -/
def start (n : Nat) (x z q m : Int) : Table :=
  let l := ((n : Int) + 1) * x
  fun i j =>
    let y := if i = j then l * (m*z - x*(m/((i : Int)+1) + m/((n : Int)-i))) else 0
    (y - q*q*m, -l*q*(m/((i : Int)-j)))

/-- Eliminate coordinate k. Truncate the correction towards zero in each
component. The diagonal shift accounts for the error on k remaining coordinates. -/
def reduceAt (pos : Bool) (a : Table) (k : Nat) : Table :=
  let p := (a k k).1
  fun i j =>
    let u := a k i
    let v := a k j
    let w := a i j
    let shift : Int := if i = j then if pos then -(2*(k:Int)) else 2*k else 0
    (w.1 - (u.1*v.1 + u.2*v.2).tdiv p + shift, w.2 - (u.1*v.2 - u.2*v.1).tdiv p)

/-- For a block of size n+1, require the pivots at coordinates n through 1
to be positive and the last pivot to have the requested strict sign. -/
def verify (pos : Bool) (a : Table) : Nat → Bool
  | 0 => if pos then decide ((a 0 0).1 > 0) else decide ((a 0 0).1 < 0)
  | n+1 => decide ((a (n+1) (n+1)).1 > 0) && verify pos (reduceAt pos a (n+1)) n

def denominator : Int := 10^40
def multiple : Int := 9419588158802421600
def centerNum : Int := 9644941894941220982833938745136211430401
def lowerNum : Int := 31581133491378037656915644462779165875058
def endpointNum : Int := 31581133 * 10^33

end WeightedHilbert.Pencil
