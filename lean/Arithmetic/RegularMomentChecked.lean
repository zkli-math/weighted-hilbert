import Arithmetic.BoxFastData

/-!
# Fixed-point expressions with denominator and logarithm checks

An expression carries the conjunction of its own domain checks and those of
its arguments. Its enclosure is used only when these checks hold.
-/
namespace WeightedHilbert.RegularMoment

structure Checked where
  box : Box
  ok : Bool
  deriving Repr, Inhabited

namespace Checked

def wrap (x : Box) : Checked := ⟨x,true⟩

instance : OfNat Checked k := ⟨wrap (OfNat.ofNat k : Box)⟩
instance : Add Checked := ⟨fun x y => ⟨x.box + y.box, x.ok && y.ok⟩⟩
instance : Neg Checked := ⟨fun x => ⟨-x.box, x.ok⟩⟩
instance : Sub Checked := ⟨fun x y => ⟨x.box - y.box, x.ok && y.ok⟩⟩
instance : Mul Checked := ⟨fun x y => ⟨x.box * y.box, x.ok && y.ok⟩⟩
instance : Pow Checked Nat := ⟨fun x n => ⟨x.box^n, x.ok⟩⟩
instance : Inv Checked :=
  ⟨fun x => ⟨x.box⁻¹, x.ok && decide (x.box.hi < 0 ∨ 0 < x.box.lo)⟩⟩
instance : Div Checked :=
  ⟨fun x y => ⟨x.box / y.box, x.ok && y.ok && decide (y.box.hi < 0 ∨ 0 < y.box.lo)⟩⟩

def log (x : Checked) : Checked := ⟨x.box.shortLog, x.ok && decide (0 < x.box.lo)⟩

def total (f : Nat → Checked) : Nat → Checked
  | 0 => 0
  | k+1 => total f k + f k

end Checked
end WeightedHilbert.RegularMoment
