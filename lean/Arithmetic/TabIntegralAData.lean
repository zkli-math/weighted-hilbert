import Arithmetic.TabIntegralOps
import Arithmetic.BoxFastData

/-!
# Integer calculation of the stopping bound

The six tables use 16 binary digits each. Products and squares are
rounded towards larger values. An input of more than 96 bits is allowed,
since discarding high bits only increases the exponential.
-/
namespace WeightedHilbert.Tab.IntCheck

def E : Nat := 2^192
def unitExp : Nat := ceilDiv (E*N) (N+1)
def mulExp (a b : Nat) : Nat := ceilDiv (a*b) E

def doubleExp (u : Nat) : Nat → Nat
  | 0 => u
  | k+1 => let t := doubleExp u k; mulExp t t

def expEntries (u : Nat) : Nat → List Nat
  | 0 => [E]
  | k+1 =>
    let t := doubleExp u k
    let v := expEntries u k
    v ++ v.map fun a => mulExp a t

def expTables (w : Nat) : Nat → Nat → List (Array Nat)
  | 0, _ => []
  | k+1, u => (expEntries u w).toArray :: expTables w k (doubleExp u w)

def productExp (w : Nat) : List (Array Nat) → Nat → Nat
  | [], _ => E
  | v::vs, x => mulExp (v[x % (2^w)]?.getD 0) (productExp w vs (x / 2^w))

def tables : List (Array Nat) := expTables 16 6 unitExp

def expUpper (x : Nat) : Nat := min unitExp (productExp 16 tables x)

def costUpper (x : Nat) : Nat :=
  let den := E - expUpper x
  let hi := (Box.fastLog E den).hi
  ceilDiv hi.toNat (2^30)

def chargeUnits (ws hs : List Nat) : Nat :=
  let total := (ws.zipWith (fun w h => w * costUpper h) hs).sum
  ceilDiv (U * (tailA*N + total)) (N*N)

def aUpper (es hs : List Nat) : Nat := chargeUnits (weights es) hs

end WeightedHilbert.Tab.IntCheck
