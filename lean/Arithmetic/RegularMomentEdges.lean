import Init

/-!
# The dyadic grid of Appendix C.1

The integer unit is 1/32. The first 32 steps have length one unit.
Each successive dyadic interval also contains 32 steps.
-/
namespace WeightedHilbert.RegularMoment

def edge (k : Nat) : Nat :=
  if k < 32 then k else (32 + k % 32) * 2 ^ ((k-32)/32)

def skip (k : Nat) : Nat := edge k / 16

def near (k : Nat) : Bool := decide (edge k < 32)

end WeightedHilbert.RegularMoment
