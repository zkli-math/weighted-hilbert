import Arithmetic.Box
import Arithmetic.RegularSeeds
import Arithmetic.RegularPencilInteger

/-!
# Integer residual comparisons for the regular masses

The coordinates have denominator 10³⁰. Each residual is evaluated at
the rational centre of the parameter box, with all row denominators
cleared. The error in the masses is rounded outwards by 10⁻¹⁵.
-/
namespace WeightedHilbert.Regular
open Pencil

def unit : Int := 10^30
def rowScale : Int := common * denominator * unit

def seedBox (z : GI) : Box :=
  let q := Box.rat (z.1*z.1 + z.2*z.2) (unit * unit)
  q + (Box.rat 1 (10^15)).err

def massBoxes (n : Nat) : Array Box := (seed n).map seedBox

def isum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | j+1 => isum f j + f j

def levelNum (n : Nat) : Int :=
  if n = 42 ∨ n = 43 then lowerNum else 31581133 * 10^33

def rowDiag (n i : Nat) : Int :=
  common * levelNum n - centerNum * (common/((i:Int)+1) + common/((n:Int)-i))

def rowSum (w : Array GI) (n i : Nat) (g : GI → Int) : Int :=
  isum (fun j => (common/((i:Int)-j)) * g w[j]!) n

def realError (w : Array GI) (n i : Nat) : Int :=
  rowDiag n i * w[i]!.1 + denominator * rowSum w n i Prod.snd - rowScale

def imagError (w : Array GI) (n i : Nat) : Int :=
  rowDiag n i * w[i]!.2 - denominator * rowSum w n i Prod.fst

def smallError (z : Int) : Bool :=
  decide (-rowScale ≤ z * 10^27 ∧ z * 10^27 ≤ rowScale)

def checkMass (w : Array GI) (n i : Nat) : Bool :=
  let m := seedBox w[i]!
  decide (3 * Box.S < m.lo ∧ m.hi < 7 * Box.S) &&
    smallError (realError w n i) && smallError (imagError w n i)

def massTest (n : Nat) : Bool :=
  let w := seed n
  decide (w.size = n) && (List.range n).all (checkMass w n)

end WeightedHilbert.Regular
