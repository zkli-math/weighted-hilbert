import Arithmetic.TabVerification

/-!
# Evaluation of the ordinary-string certificate

Only this evaluation uses the Lean compiler. The implication from a
successful Boolean test to the mathematical estimates is a separate
kernel proof, for arbitrary input.
-/

namespace WeightedHilbert.Tab.Data

def witness : Files where
  rows := include_str "../../anc/rows.txt"
  lists := include_str "../../anc/lists.txt"
  bases := include_str "../../anc/bases.txt"
  mesh := include_str "../../anc/mesh.txt"
  grid := include_str "../WeightedHilbert/Data/ordinary.txt"

set_option maxHeartbeats 0 in
theorem verified : verify witness = true := by native_decide

end WeightedHilbert.Tab.Data
