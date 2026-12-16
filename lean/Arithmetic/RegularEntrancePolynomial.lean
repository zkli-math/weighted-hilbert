import Init

/-!
# Polynomial operations in the small entrance test

The formulas are shared by real numbers and the interval evaluator.
After clearing the fifth power the constant and linear coefficients
vanish identically. The remaining four powers and constant are stored.
-/
namespace WeightedHilbert.RegularEntrance

structure Quartic (A : Type) where
  c0 : A
  c1 : A
  c2 : A
  c3 : A
  c4 : A
  deriving Inhabited, Repr

variable {A : Type} [Add A] [Mul A]

def Quartic.eval (p : Quartic A) (y : A) : A :=
  p.c0 + y * (p.c1 + y * (p.c2 + y * (p.c3 + y * p.c4)))

variable [OfNat A 1] [Sub A] [Neg A] [Pow A Nat] [OfNat A 2] [OfNat A 3]
  [OfNat A 5] [OfNat A 10]

def coefficients (n j B C T : A) : Quartic A :=
  let d := n - 1
  let L := (d - 2*j)*B + C
  let b1 := 3*j*B + C
  let b2 := 3*j^2*B + 2*j*C
  let b3 := j^3*B + j^2*C + T
  ⟨b2 + d*b1 - n*B - 10*j^2*B - 5*j*L,
   b3 + d*b2 - n*b1 - 10*j^3*B - 10*j^2*L,
   d*b3 - n*b2 - 5*j^4*B - 10*j^3*L,
   -(n*b3) - j^5*B - 5*j^4*L,
   -(j^5*L)⟩

end WeightedHilbert.RegularEntrance
