import WeightedHilbert.CellSeeds
import WeightedHilbert.CellBounds

/-!
# Checking the 43-point rows

Each reduction verifies the real parts, the vanishing imaginary parts
and the strict bound for one row. The reductions use no compiled code.
-/
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false
namespace WeightedHilbert.Cells

private theorem row43_0 : check 43 seeds43 0 = true := by decide +kernel
private theorem row43_1 : check 43 seeds43 1 = true := by decide +kernel
private theorem row43_2 : check 43 seeds43 2 = true := by decide +kernel
private theorem row43_3 : check 43 seeds43 3 = true := by decide +kernel
private theorem row43_4 : check 43 seeds43 4 = true := by decide +kernel
private theorem row43_5 : check 43 seeds43 5 = true := by decide +kernel
private theorem row43_6 : check 43 seeds43 6 = true := by decide +kernel
private theorem row43_7 : check 43 seeds43 7 = true := by decide +kernel
private theorem row43_8 : check 43 seeds43 8 = true := by decide +kernel
private theorem row43_9 : check 43 seeds43 9 = true := by decide +kernel
private theorem row43_10 : check 43 seeds43 10 = true := by decide +kernel
private theorem row43_11 : check 43 seeds43 11 = true := by decide +kernel
private theorem row43_12 : check 43 seeds43 12 = true := by decide +kernel
private theorem row43_13 : check 43 seeds43 13 = true := by decide +kernel
private theorem row43_14 : check 43 seeds43 14 = true := by decide +kernel
private theorem row43_15 : check 43 seeds43 15 = true := by decide +kernel
private theorem row43_16 : check 43 seeds43 16 = true := by decide +kernel
private theorem row43_17 : check 43 seeds43 17 = true := by decide +kernel
private theorem row43_18 : check 43 seeds43 18 = true := by decide +kernel
private theorem row43_19 : check 43 seeds43 19 = true := by decide +kernel
private theorem row43_20 : check 43 seeds43 20 = true := by decide +kernel
private theorem row43_21 : check 43 seeds43 21 = true := by decide +kernel
private theorem row43_22 : check 43 seeds43 22 = true := by decide +kernel
private theorem row43_23 : check 43 seeds43 23 = true := by decide +kernel
private theorem row43_24 : check 43 seeds43 24 = true := by decide +kernel
private theorem row43_25 : check 43 seeds43 25 = true := by decide +kernel
private theorem row43_26 : check 43 seeds43 26 = true := by decide +kernel
private theorem row43_27 : check 43 seeds43 27 = true := by decide +kernel
private theorem row43_28 : check 43 seeds43 28 = true := by decide +kernel
private theorem row43_29 : check 43 seeds43 29 = true := by decide +kernel
private theorem row43_30 : check 43 seeds43 30 = true := by decide +kernel
private theorem row43_31 : check 43 seeds43 31 = true := by decide +kernel
private theorem row43_32 : check 43 seeds43 32 = true := by decide +kernel
private theorem row43_33 : check 43 seeds43 33 = true := by decide +kernel
private theorem row43_34 : check 43 seeds43 34 = true := by decide +kernel
private theorem row43_35 : check 43 seeds43 35 = true := by decide +kernel
private theorem row43_36 : check 43 seeds43 36 = true := by decide +kernel
private theorem row43_37 : check 43 seeds43 37 = true := by decide +kernel
private theorem row43_38 : check 43 seeds43 38 = true := by decide +kernel
private theorem row43_39 : check 43 seeds43 39 = true := by decide +kernel
private theorem row43_40 : check 43 seeds43 40 = true := by decide +kernel
private theorem row43_41 : check 43 seeds43 41 = true := by decide +kernel
private theorem row43_42 : check 43 seeds43 42 = true := by decide +kernel
private theorem row43_43 : check 43 seeds43 43 = true := by decide +kernel

theorem ok43 : OK 43 seeds43 := by
  intro i hi
  interval_cases i
  · exact row43_0
  · exact row43_1
  · exact row43_2
  · exact row43_3
  · exact row43_4
  · exact row43_5
  · exact row43_6
  · exact row43_7
  · exact row43_8
  · exact row43_9
  · exact row43_10
  · exact row43_11
  · exact row43_12
  · exact row43_13
  · exact row43_14
  · exact row43_15
  · exact row43_16
  · exact row43_17
  · exact row43_18
  · exact row43_19
  · exact row43_20
  · exact row43_21
  · exact row43_22
  · exact row43_23
  · exact row43_24
  · exact row43_25
  · exact row43_26
  · exact row43_27
  · exact row43_28
  · exact row43_29
  · exact row43_30
  · exact row43_31
  · exact row43_32
  · exact row43_33
  · exact row43_34
  · exact row43_35
  · exact row43_36
  · exact row43_37
  · exact row43_38
  · exact row43_39
  · exact row43_40
  · exact row43_41
  · exact row43_42
  · exact row43_43

end WeightedHilbert.Cells
