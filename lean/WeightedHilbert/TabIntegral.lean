import WeightedHilbert.TabIntegralCharge
import WeightedHilbert.TabIntegralPass

/-!
# Integral estimates for the finite table

Appendix D.3 and the chord bound in D.4. For a valid profile,
`IntCheck.valid.a_int_le` bounds its charge in units of 10⁻¹³.
For a pair of valid profiles on the same mesh, `IntCheck.valid.j_one`
and `IntCheck.valid.j_chord_rat` bound their passage cost using integer
scalar products in units of 2⁻⁷⁴. The latter assumes the checked
no-crossing condition on one interval of the grid. These estimates
apply to any mesh and any lists of heights passing the stated checks.
-/

