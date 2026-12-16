import WeightedHilbert.Strings

/-!
# Quantities used in the finite table

The two endpoint exponents on a row are `K` and `L`. The quantities
`charge` and `passing` are evaluated on individual functions, allowing
the interval estimates to be developed independently of the row data.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Tab
open Strings Stopping

def D₀ : ℝ := 60600957202895 / 10^13
def T₀ : ℝ := 99215055 / 10^7

/-- The stopping integral at an endpoint exponent. -/
def charge (f : ℝ → ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), F (f v) / v^2

/-- The two passing integrals, using the forward and backward exponents. -/
def passing (f g : ℝ → ℝ) (y : ℝ) : ℝ :=
  (∫ v in Ioi (0 : ℝ), f v / (1+y*v)^2) +
  ∫ v in Ioo (0 : ℝ) (1/(2*y)), g v / (1-y*v)^2

/-- The affine expression in the auxiliary variable `z` of Appendix D.4.
Here `P` is the actual profile of the receiving row. -/
def upper (P C₁ Cρ : ℝ → ℝ) (y z : ℝ) : ℝ :=
  P (y/(1+y))/(1+y) + y*C₁ y - (z-y)/ell ρ * (C₁ y-Cρ y)

end WeightedHilbert.Tab
