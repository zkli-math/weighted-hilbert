import Arithmetic.Box

/-!
# Faster stopping logarithms

We need log(a/b) with 0 < b ≤ a many times. First remove a power of two,
then round the remaining ratio down to a multiple of 1/16384. A table
gives the logarithm of this multiple. Three terms of the same odd series
as in Box suffice for the small final correction.
-/
namespace WeightedHilbert.Box

def logScale : Int := 16384

def logTable : Array Box :=
  Array.ofFn fun j : Fin 16385 => log12 (logScale + j.val) logScale

def correction (a b : Int) : Box :=
  let u := rat (a-b) (a+b)
  let t := pmul u u
  pmul (u+u) (series t 3 1) + (⟨0,131072⟩ : Box)

def logMantissa (a b : Int) : Box :=
  let p := (a*logScale)/b
  correction (a*logScale) (p*b) + logTable[(p-logScale).toNat]!

def fastLog (a b : Int) : Box :=
  let j := (a / b).toNat.log2
  logMantissa a (b * (2:Int)^j) + (j : Box) * logTwo

/-- Two-sided version used on the grids for the progression calculation. -/
def shortRatio (a b : Int) : Box :=
  if a < b then -fastLog b a else fastLog a b

def shortLog (a : Box) : Box :=
  ⟨(shortRatio a.lo S).lo, (shortRatio a.hi S).hi⟩

end WeightedHilbert.Box
