import Arithmetic.TabPolynomialData

/-!
# Grouping the univariate table comparisons

Each grid interval has the same two kinds of internal pairs and the
same four lists of inward rays. Separate backward lists allow a ratio
that is forced to equal one at an end to be omitted.
-/
namespace WeightedHilbert.Tab

structure D4Row where
  V : Array Int
  lifted : Bool
  allow : Int
  deriving Inhabited, Repr

structure D4Groups where
  front1 : Array (Nat × Nat)
  frontη : Array (Nat × Nat)
  back1 : Array (Nat × Nat)
  backη : Array (Nat × Nat)
  inward : Array (Array Nat)
  deriving Inhabited, Repr

structure D4Input where
  X : List Rat
  rows : Array D4Row
  Z : Array (Array Int)
  M : Array Rat
  groups : D4Groups
  deriving Inhabited, Repr

/-- Each entry is the pair of rounded values of J at 1 and ρ. -/
abbrev D4Values := Array (Int × Int)

end WeightedHilbert.Tab
