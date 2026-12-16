import Arithmetic.TabLineQData
import WeightedHilbert.TabLine

/-!
# Exact evaluation of the common end profile
-/
namespace WeightedHilbert.Tab

theorem cast_lineQ (X : List ℚ) (V : List ℤ) (z : ℚ) :
    (lineQ X V z : ℝ) = line X V (z:ℝ) := by
  induction X generalizing V with
  | nil => cases V <;> simp [lineQ, line]
  | cons a X ih =>
    cases X with
    | nil => cases V <;> simp [lineQ,line]
    | cons b xs =>
      cases V with
      | nil => simp [lineQ,line]
      | cons u V =>
        cases V with
        | nil => simp [lineQ,line]
        | cons v vs =>
          rw [lineQ,line]
          by_cases hz : z ≤ b
          · rw [if_pos hz, if_pos (Rat.cast_le.mpr hz)]
            simp [chord]
          · rw [if_neg hz, if_neg (mt Rat.cast_le.mp hz)]
            exact ih (v::vs)

end WeightedHilbert.Tab
