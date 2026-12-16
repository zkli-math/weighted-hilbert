/-!
# Arithmetic checks on a finite profile

The knot vector runs from zero to one half. The initial ordinate
is D₀ in units of 10⁻¹³.
-/
namespace WeightedHilbert.Tab

/-- Check the right endpoint, positivity, ordering and the derivative
bound at each left endpoint. -/
def lineSteps : List Rat → List Int → Bool
  | [a], [u] => decide (a = 1/2 ∧ 0 < u)
  | a::b::xs, u::v::vs =>
    decide (a < b ∧ 0 < u ∧ (1-a)*((v:Rat)-u) ≤ (b-a)*u) && lineSteps (b::xs) (v::vs)
  | _, _ => false

def lineCheck (X : List Rat) (V : List Int) : Bool :=
  decide (X.head? = some 0 ∧ V.head? = some 60600957202895) && lineSteps X V

end WeightedHilbert.Tab
