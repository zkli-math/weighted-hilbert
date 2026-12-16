import Arithmetic.TabPolynomialGroups

/-!
# Layout of the finite certificate

The lists are in lexicographic order of length, left and right labels
and marked gap. Sites and ray identifiers are zero-based. All prices,
reserves and stopping allowances are in units of 10⁻¹³. Each true flag
in `flat` is separately checked to imply equality of the two exponents.
-/
namespace WeightedHilbert.Tab

structure Layout extends D4Input where
  price : Array Int
  A : Array Int
  C : Array Int
  rev : Array Nat
  lists : Array (Array Nat)
  flat : Array Bool
  deriving Inhabited, Repr

end WeightedHilbert.Tab
