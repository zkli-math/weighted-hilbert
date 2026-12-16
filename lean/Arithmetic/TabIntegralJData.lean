import Arithmetic.TabIntegralOps
import Arithmetic.DotData

/-! The integer upper bound for the sum of the two passage costs at an endpoint. -/
namespace WeightedHilbert.Tab.IntCheck

def jUpper (n d : Nat) (es hs ks : List Nat) : Nat :=
  overhead + (dot (area es hs).toArray (kp n d es).toArray +
    dot (area es ks).toArray (km n d es).toArray)

end WeightedHilbert.Tab.IntCheck
