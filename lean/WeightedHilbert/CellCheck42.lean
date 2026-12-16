import WeightedHilbert.CellSeeds
import WeightedHilbert.CellBounds

/-!
# Checking the 42-point rows

Each reduction verifies the real parts, the vanishing imaginary parts
and the strict bound for one row. The reductions use no compiled code.
-/
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false
namespace WeightedHilbert.Cells

private theorem row42_0 : check 42 seeds42 0 = true := by decide +kernel
private theorem row42_1 : check 42 seeds42 1 = true := by decide +kernel
private theorem row42_2 : check 42 seeds42 2 = true := by decide +kernel
private theorem row42_3 : check 42 seeds42 3 = true := by decide +kernel
private theorem row42_4 : check 42 seeds42 4 = true := by decide +kernel
private theorem row42_5 : check 42 seeds42 5 = true := by decide +kernel
private theorem row42_6 : check 42 seeds42 6 = true := by decide +kernel
private theorem row42_7 : check 42 seeds42 7 = true := by decide +kernel
private theorem row42_8 : check 42 seeds42 8 = true := by decide +kernel
private theorem row42_9 : check 42 seeds42 9 = true := by decide +kernel
private theorem row42_10 : check 42 seeds42 10 = true := by decide +kernel
private theorem row42_11 : check 42 seeds42 11 = true := by decide +kernel
private theorem row42_12 : check 42 seeds42 12 = true := by decide +kernel
private theorem row42_13 : check 42 seeds42 13 = true := by decide +kernel
private theorem row42_14 : check 42 seeds42 14 = true := by decide +kernel
private theorem row42_15 : check 42 seeds42 15 = true := by decide +kernel
private theorem row42_16 : check 42 seeds42 16 = true := by decide +kernel
private theorem row42_17 : check 42 seeds42 17 = true := by decide +kernel
private theorem row42_18 : check 42 seeds42 18 = true := by decide +kernel
private theorem row42_19 : check 42 seeds42 19 = true := by decide +kernel
private theorem row42_20 : check 42 seeds42 20 = true := by decide +kernel
private theorem row42_21 : check 42 seeds42 21 = true := by decide +kernel
private theorem row42_22 : check 42 seeds42 22 = true := by decide +kernel
private theorem row42_23 : check 42 seeds42 23 = true := by decide +kernel
private theorem row42_24 : check 42 seeds42 24 = true := by decide +kernel
private theorem row42_25 : check 42 seeds42 25 = true := by decide +kernel
private theorem row42_26 : check 42 seeds42 26 = true := by decide +kernel
private theorem row42_27 : check 42 seeds42 27 = true := by decide +kernel
private theorem row42_28 : check 42 seeds42 28 = true := by decide +kernel
private theorem row42_29 : check 42 seeds42 29 = true := by decide +kernel
private theorem row42_30 : check 42 seeds42 30 = true := by decide +kernel
private theorem row42_31 : check 42 seeds42 31 = true := by decide +kernel
private theorem row42_32 : check 42 seeds42 32 = true := by decide +kernel
private theorem row42_33 : check 42 seeds42 33 = true := by decide +kernel
private theorem row42_34 : check 42 seeds42 34 = true := by decide +kernel
private theorem row42_35 : check 42 seeds42 35 = true := by decide +kernel
private theorem row42_36 : check 42 seeds42 36 = true := by decide +kernel
private theorem row42_37 : check 42 seeds42 37 = true := by decide +kernel
private theorem row42_38 : check 42 seeds42 38 = true := by decide +kernel
private theorem row42_39 : check 42 seeds42 39 = true := by decide +kernel
private theorem row42_40 : check 42 seeds42 40 = true := by decide +kernel
private theorem row42_41 : check 42 seeds42 41 = true := by decide +kernel
private theorem row42_42 : check 42 seeds42 42 = true := by decide +kernel

theorem ok42 : OK 42 seeds42 := by
  intro i hi
  interval_cases i
  · exact row42_0
  · exact row42_1
  · exact row42_2
  · exact row42_3
  · exact row42_4
  · exact row42_5
  · exact row42_6
  · exact row42_7
  · exact row42_8
  · exact row42_9
  · exact row42_10
  · exact row42_11
  · exact row42_12
  · exact row42_13
  · exact row42_14
  · exact row42_15
  · exact row42_16
  · exact row42_17
  · exact row42_18
  · exact row42_19
  · exact row42_20
  · exact row42_21
  · exact row42_22
  · exact row42_23
  · exact row42_24
  · exact row42_25
  · exact row42_26
  · exact row42_27
  · exact row42_28
  · exact row42_29
  · exact row42_30
  · exact row42_31
  · exact row42_32
  · exact row42_33
  · exact row42_34
  · exact row42_35
  · exact row42_36
  · exact row42_37
  · exact row42_38
  · exact row42_39
  · exact row42_40
  · exact row42_41
  · exact row42_42

end WeightedHilbert.Cells
