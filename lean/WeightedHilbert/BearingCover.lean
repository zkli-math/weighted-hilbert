import WeightedHilbert.BearingTests

/-!
# Summing prices over disjoint intervals

The nonnegative g accounts for the uncovered set, as seen from each
site. The angle estimate uses its total on the row.
-/
noncomputable section
open MeasureTheory Finset
namespace WeightedHilbert.Bearing
open Profile

def Cover (a μ : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ} {x b : Fin n → ℝ} {s : Finset (Block b)},
    Layout x b s → ∀ B ∈ s, 0 ≤ chargeB x s B ∧
    ∃ g : Fin B.len → ℝ, (∀ i, 0 ≤ g i ∧ Paid (x (B.site i)) (bill x s B a i) ∧
        b (B.site i) * price (x (B.site i)) (bill x s B a i) + g i
           ≤ 2*Real.pi*μ + C*chargeB x s B) ∧
    (chargeB x s B + (∑ r, g r) ≤ 1 → ∀ i j : Fin B.len, i.val+1 = j.val →
      Integrable (weighted (x (B.site i)) (x (B.site j)) (bill x s B a i) (bill x s B a j)) ∧
      (angle (x (B.site i)) (x (B.site j)) (bill x s B a i) (bill x s B a j) -
        (reference a i j + 2 * Real.pi * (shift a i - shift a j))) ^ 2 ≤
        C * (chargeB x s B + ∑ r, g r))

end WeightedHilbert.Bearing
