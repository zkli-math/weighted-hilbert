import Init

/-! Rational interpolation at the common knots. -/
namespace WeightedHilbert.Tab

def lineQ : List Rat → List Int → Rat → Rat
  | a::b::xs, u::v::vs, z =>
    if z ≤ b then ((b-z)*((u:Rat)/10^13)+(z-a)*((v:Rat)/10^13))/(b-a)
    else lineQ (b::xs) (v::vs) z
  | _, u::_, _ => (u:Rat)/10^13
  | _, _, _ => 0

end WeightedHilbert.Tab
