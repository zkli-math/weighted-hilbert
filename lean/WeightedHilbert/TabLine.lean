import Arithmetic.TabLineData
import WeightedHilbert.TabData
import WeightedHilbert.TabIntegralBase

/-!
# Knot and value data for the finite table

The common abscissas include zero and one half. No extra knot at one
is needed. The profile is constant to the right of the last knot.
Knot values and the initial price are given in units of 10⁻¹³.
-/
noncomputable section
namespace WeightedHilbert.Tab

def knots (X : List ℚ) : Set ℝ := {x | ∃ q ∈ X, x = (q : ℝ)}

/-- The unmodified profile, interpolated affinely on consecutive knots. -/
def line : List ℚ → List ℤ → ℝ → ℝ
  | a::b::xs, u::v::vs, z =>
    if z ≤ (b : ℝ) then chord a b ((u:ℝ)/10^13) ((v:ℝ)/10^13) z
    else line (b::xs) (v::vs) z
  | _, u::_, _ => (u:ℝ)/10^13
  | _, _, _ => 0

end WeightedHilbert.Tab
