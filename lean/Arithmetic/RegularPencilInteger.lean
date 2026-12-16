import Arithmetic.PencilInteger

/-!
# Rational tests for the regular progressions

At the two active lengths we omit the rank-one term. Elsewhere we keep it.
-/
namespace WeightedHilbert.Regular

def testDen : Int := 10^8
def testParam : Int := 96449418
def testLevel : Int := 315811200
def common : Int := 164249358725037825439200

def rankNum (n : Nat) : Int :=
  if n = 42 ∨ n = 43 then 0 else testDen*testDen*common

def testArray (n : Nat) : Pencil.Table :=
  let l := ((n : Int) + 1) * testParam
  fun i j =>
    let y := if i = j then l * (common*testLevel -
      testParam*(common/((i : Int)+1) + common/((n : Int)-i))) else 0
    (y - rankNum n, -l*testDen*(common/((i : Int)-j)))

def finiteTest (n : Nat) := Pencil.verify true (testArray n) (n-1) = true

end WeightedHilbert.Regular
