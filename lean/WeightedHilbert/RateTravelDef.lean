import WeightedHilbert.ProfilePoint

/-!
# The contribution from sites outside the marked string

The cutoff in the index difference excludes all other sites of the same
marked string. Distances here refer to the configuration after compression.
-/
noncomputable section
namespace WeightedHilbert.RateTravel

variable {n : ℕ}

open scoped Classical in
def travel (y b : Fin n → ℝ) (u : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, if Strings.ActiveBlock b i then
    ∑ k : Fin n, if k.val + 43 ≤ i.val ∨ i.val + 43 ≤ k.val then
      Profile.sizeOf b u k * b k * b i ^ 3 / |y i - y k| ^ 4
    else 0
  else 0

end WeightedHilbert.RateTravel
