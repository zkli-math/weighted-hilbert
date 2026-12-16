import WeightedHilbert.RateBase

/-!
# Rational products of translated progression profiles

The hypotheses for the finite construction concern only the original unit string.
The radii and centers of its copies are the data in RateBase.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators
namespace WeightedHilbert.Rate

variable {n : ℕ}

structure ProductData (a μ : ℝ) (v : Fin n → ℂ) : Prop where
  size : n ≤ 43
  bound : ∀ j, mass v j ≤ 7
  sum : (∑ j, v j) = ((a*((n:ℝ)+1):ℝ):ℂ)
  reflect : ∀ j, v j.rev = conj (v j)
  solve : ∀ j, cauchy (grid n) v 1 (grid n j) =
    ((μ - a * endWeight n j : ℝ) : ℂ) * v j

variable {ι : Type}

def factor (t r : ι → ℝ) (v : Fin n → ℂ) (B : ι) (z : ℂ) : ℂ :=
  1 + Complex.I * ∑ j, ((r B:ℂ) * v j) / (z - (sites t r n (B,j):ℂ))

def second (t r : ι → ℝ) (v : Fin n → ℂ) (B : ι) (z : ℂ) : ℂ :=
  ∑ j, ((r B:ℂ) * v j) / (z - (sites t r n (B,j):ℂ))^2

variable [Fintype ι] [DecidableEq ι]

def multiplier (t r : ι → ℝ) (v : Fin n → ℂ) (i : ι × Fin n) : ℂ :=
  ∏ A ∈ Finset.univ.erase i.1, factor t r v A (sites t r n i)

/-- The coefficient at each pole of the product. -/
def weightVec (t r : ι → ℝ) (v : Fin n → ℂ) (i : ι × Fin n) : ℂ :=
  (r i.1:ℂ) * v i.2 * multiplier t r v i

end WeightedHilbert.Rate
