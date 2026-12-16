import Arithmetic.DotData
import Arithmetic.Box

/-!
# Packed moments and kernel values

Each v-cell contributes the two linear moments and the correction.
Quantization before multiplying gives a product that is exact in the
finer units of Box. The arrays may be packed once and reused.
-/
namespace WeightedHilbert.Box

structure Triple where
  x : Box
  y : Box
  z : Box
  deriving Inhabited, Repr

def good (X : Box) : Bool := decide (0 ≤ X.lo ∧ X.lo ≤ X.hi)

def Triple.valid (a : Triple) : Bool := good a.x && good a.y && good a.z

def cut : Int := 2^72
def boost : Int := 2^24

def down48 (b : Box) : Nat := (b.lo / cut).toNat
def up48 (b : Box) : Nat := (-( -b.hi / cut)).toNat

def flat (f : Box → Nat) (a : Triple) : List Nat := [f a.x, f a.y, f a.z]

def lower (A : Array Triple) : Array Nat := (A.toList.flatMap (flat down48)).toArray
def upper (A : Array Triple) : Array Nat := (A.toList.flatMap (flat up48)).toArray
def pack (A : Array Triple) : Array Nat × Array Nat := (lower A, upper A)

def packedDot (X Y : Array Nat × Array Nat) : Box :=
  ⟨(Tab.dot X.1 Y.1 : Int) * boost, (Tab.dot X.2 Y.2 : Int) * boost⟩

def dot (A B : Array Triple) : Box := packedDot (pack A) (pack B)

end WeightedHilbert.Box
