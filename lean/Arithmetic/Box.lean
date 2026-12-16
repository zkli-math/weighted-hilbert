/-!
# Fixed-point operations for the regular profiles

In a box, the endpoints are integers in units of 2⁻¹²⁰. This file needs
only the Lean prelude. The proofs interpreting each operation over the
reals are in BoxReal and BoxLog.
-/

namespace WeightedHilbert

structure Box where
  lo : Int
  hi : Int
  deriving Repr, Inhabited, DecidableEq

namespace Box

def S : Int := 2 ^ 120

def point (a : Int) : Box := ⟨a, a⟩
def ofInt (a : Int) : Box := point (a * S)
instance : NatCast Box := ⟨fun n => ofInt n⟩
instance : OfNat Box n := ⟨ofInt n⟩

def rat (a b : Int) : Box := ⟨a * S / b, - (-(a * S) / b)⟩

def add (a b : Box) : Box := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : Box) : Box := ⟨-a.hi, -a.lo⟩

def mul (a b : Box) : Box :=
  let r := a.lo * b.lo
  let s := a.lo * b.hi
  let t := a.hi * b.lo
  let u := a.hi * b.hi
  ⟨min (min r s) (min t u) / S, - (-max (max r s) (max t u) / S)⟩

def pmul (a b : Box) : Box :=
  ⟨a.lo * b.lo / S, - (-(a.hi * b.hi) / S)⟩

/-- Mathematical floor even for a negative denominator. -/
def down (a b : Int) : Int :=
  if b < 0 then (-a) / (-b) else a / b

def inv (a : Box) : Box := ⟨down (S*S) a.hi, -down (-(S*S)) a.lo⟩

instance : Add Box := ⟨add⟩
instance : Neg Box := ⟨neg⟩
instance : Sub Box := ⟨fun a b => a + -b⟩
instance : Mul Box := ⟨mul⟩
instance : Inv Box := ⟨inv⟩
instance : Div Box := ⟨fun a b => a * b⁻¹⟩

def pow (a : Box) : Nat → Box
  | 0 => 1
  | k + 1 => pow a k * a

instance : Pow Box Nat := ⟨pow⟩

def hull (a b : Box) : Box := ⟨min a.lo b.lo, max a.hi b.hi⟩
def err (a : Box) : Box :=
  let z := max (-a.lo) a.hi
  ⟨-z, z⟩

/-- Horner's rule for 1/k + t/(k+2) + ... with n terms. -/
def series (t : Box) : Nat → Nat → Box
  | 0, _ => 0
  | n+1, k => rat 1 k + pmul t (series t n (k+2))

def log12 (a b : Int) : Box :=
  let u := rat (a-b) (a+b)
  let t := pmul u u
  pmul (u+u) (series t 40 1) + (⟨0,1⟩ : Box)

def logTwo : Box := log12 2 1

def logUp (a b : Int) : Box :=
  let j := (a / b).toNat.log2
  log12 a (b * (2:Int)^j) + (j : Box) * logTwo

def logRatio (a b : Int) : Box :=
  if a < b then -logUp b a else logUp a b

def log (a : Box) : Box :=
  ⟨(logRatio a.lo S).lo, (logRatio a.hi S).hi⟩

end Box
end WeightedHilbert
