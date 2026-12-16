import WeightedHilbert.RegularEntranceFast
import WeightedHilbert.RegularMoment

/-!
# Direct interface to the C.1 cell integrals

The same numerical tests can run on the computed cell functions or on
a precomputed array with the same enclosure guarantees.
-/
noncomputable section
namespace WeightedHilbert.RegularEntrance
open RegularMoment

variable {n : ℕ} {m : Fin n → ℝ} {bm : Array Box}

theorem moments_of_cells (hn : n ≤ 55) (hm : ∀ i, 0 < m i)
    (hb : ∀ i : Fin n, bm[i.val]!.Contains (m i))
    (ok : ∀ i : Fin n, ∀ k < 608, cellOK n bm i.val k = true) :
    Moments m (leftBox n bm) (rightBox n bm) where
  lo i k hk := left_contains hn hk hm hb i (ok i k hk)
  hi i k hk := right_contains hn hk hm hb i (ok i k hk)

end WeightedHilbert.RegularEntrance
