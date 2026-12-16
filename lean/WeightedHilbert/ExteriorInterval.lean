import Arithmetic.RegularMassData
import Arithmetic.RegularEntranceData

/-!
# A single box for the exterior comparison

Write s = t². The only varying argument of this check is s, and
the entire closed interval from 0 to 1/216² is tested at once.
-/
namespace WeightedHilbert.Exterior
open Regular RegularEntrance

def centerBox (n : Nat) := Box.rat ((n:Int)+1) 2

def rangeBox : Box := (0:Box).hull (Box.rat 1 (216^2))

def coord (a : Int) := Box.rat a unit + (Box.rat 1 (10^18)).err

def offset (n i : Nat) := (i:Box) + 1 - centerBox n

def zBox (n i : Nat) := (offset n i)^2 * rangeBox

def qBox (n i : Nat) := (1 - zBox n i)⁻¹

def realBox (n i : Nat) := coord (seed n)[i]!.1
def imagBox (n i : Nat) := coord (seed n)[i]!.2

def aBox (n : Nat) := total n (fun i => realBox n i * qBox n i)
def bBox (n : Nat) := total n (fun i => offset n i * imagBox n i * qBox n i)
def eBox (n : Nat) := total n (realBox n)
def jBox (n : Nat) := total n
  (fun i => (offset n i)^2 * realBox n i * (3-zBox n i) * (qBox n i)^2)
def wBox (n : Nat) := total n
  (fun i => offset n i * imagBox n i * (qBox n i)^2)

def numeratorBox (n : Nat) : Box :=
  let J := jBox n
  J - (eBox n + rangeBox*J)*bBox n + 2*wBox n*aBox n

def marginBox (n : Nat) : Box :=
  let M := massTotal n (massBoxes n)
  Box.rat 241 250 * ((n:Box)+1) * ((centerBox n)^2+M) -
    (numeratorBox n + Box.rat 1 108 * M^2)

def comparison (n : Nat) : Bool :=
  (List.range n).all (fun i => decide (0 < ((1:Box) - zBox n i).lo)) &&
  decide (500 * Box.S < (marginBox n).lo)

end WeightedHilbert.Exterior

