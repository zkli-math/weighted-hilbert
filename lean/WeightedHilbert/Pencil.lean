import WeightedHilbert.PencilModel
import WeightedHilbert.PencilChecks

/-!
# The six strict comparisons from Section 4

The integer test uses the unbordered form. Exact scaling, the signed bounds
for rounded square completion, and the six computations all have Lean proofs.
-/
noncomputable section
namespace WeightedHilbert.Pencil

private theorem denom_pos : 0 < denominator := by decide +kernel

private theorem center_pos : 0 < centerNum := by decide +kernel

private theorem center_value : (centerNum : ℝ)/denominator = c := by
  norm_num [centerNum, denominator, c]

private theorem lower_value : (lowerNum : ℝ)/denominator = L := by
  norm_num [lowerNum, denominator, L]

private theorem upper_value : ((lowerNum + 1 : ℤ) : ℝ)/denominator = L + ε := by
  norm_num [lowerNum, denominator, L, ε]

private theorem anchor_value : (endpointNum : ℝ)/denominator = 31581133/10^7 := by
  norm_num [endpointNum, denominator]

theorem anchor42 : Strict 42 (964/1000) (31581133/10^7) := by
  have hh := strict_of_check (k := 41) (by decide) (964*10^37) endpointNum denominator
    (by decide +kernel) denom_pos check42_anchor
  rw [anchor_value, show ((964 * 10^37 : ℤ) : ℝ)/denominator = 964/1000 by
    norm_num [denominator]] at hh
  exact hh

theorem anchor43 : Strict 43 (965/1000) (31581133/10^7) := by
  have hh := strict_of_check (k := 42) (by decide) (965*10^37) endpointNum denominator
    (by decide +kernel) denom_pos check43_anchor
  rw [anchor_value, show ((965 * 10^37 : ℤ) : ℝ)/denominator = 965/1000 by
    norm_num [denominator]] at hh
  exact hh

theorem lower42 : Exceeds 42 c L := by
  rw [← center_value, ← lower_value]
  exact exceeds_of_check (k := 41) (by decide) _ _ _ center_pos denom_pos check42_lower

theorem lower43 : Exceeds 43 c L := by
  rw [← center_value, ← lower_value]
  exact exceeds_of_check (k := 42) (by decide) _ _ _ center_pos denom_pos check43_lower

theorem upper42 : Strict 42 c (L + ε) := by
  rw [← center_value, ← upper_value]
  exact strict_of_check (k := 41) (by decide) _ _ _ center_pos denom_pos check42_upper

theorem upper43 : Strict 43 c (L + ε) := by
  rw [← center_value, ← upper_value]
  exact strict_of_check (k := 42) (by decide) _ _ _ center_pos denom_pos check43_upper

/-- The six finite comparisons used in the crossing argument. -/
theorem six : Six :=
  ⟨anchor42, anchor43, lower42, lower43, upper42, upper43⟩

end WeightedHilbert.Pencil
