import WeightedHilbert.DegreeSeed
import WeightedHilbert.DegreeHead

/-!
# Checks at a second prime

These tests certify a root of degree at least 1890 in finite
characteristic. They are independent of the modular resultant
calculation in Python. Each evaluation is by kernel reduction.
-/
namespace WeightedHilbert.Degree.Seed
open Radix

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option Elab.async false

theorem diagonals : diagonalTest p := by decide +kernel

theorem level_linear : digit level 1 = 25390813 := by decide +kernel

theorem level_ok : good 1890 32 level = true := by decide +kernel

theorem parameter_ok : good 1890 32 parameter = true := by decide +kernel

theorem u_ok : ∀ j, good 1890 32 (u j) = true := by decide +kernel

theorem v_ok : ∀ j, good 1890 32 (v j) = true := by decide +kernel

theorem u_solves : ∀ i, checkRow p c 1890 imaginary level parameter u left i = true := by
  decide +kernel

theorem v_solves : ∀ i, checkRow p c 1890 imaginary level parameter v right i = true := by
  decide +kernel

end WeightedHilbert.Degree.Seed
