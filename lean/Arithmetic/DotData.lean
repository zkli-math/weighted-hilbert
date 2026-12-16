/-!
# An executable integer scalar product

A typical dot product uses fewer than 2048 pairs, each member smaller
than 2⁵². Split the factors in radix 2²⁶ and sum the three coefficients
separately. Larger inputs go to the unrestricted natural-number sum.
Dot.lean proves agreement with the ordinary definition in every case.
-/
namespace WeightedHilbert.Tab

namespace Dot

@[inline] def low (x : Nat) : UInt64 := x.toUInt64 &&& 67108863
@[inline] def high (x : Nat) : UInt64 := x.toUInt64 >>> 26

def unpack (a b c : UInt64) : Nat :=
  a.toNat + b.toNat * 67108864 + c.toNat * 4503599627370496

/-- Keep the large numeral outside the inner loop in compiled code. -/
@[noinline] def smallBound : Nat := 4503599627370496

def loop (x y : Array Nat) : Nat → Nat → UInt64 → UInt64 → UInt64 → Nat
  | 0, n, a, b, c => n + unpack a b c
  | k+1, n, a, b, c =>
    let r := x[k]!
    let s := y[k]!
    if k < 2048 ∧ r < smallBound ∧ s < smallBound then
      let l := low r
      let h := high r
      let t := low s
      let u := high s
      loop x y k n (a + l*t) (b + (l*u + h*t)) (c + h*u)
    else
      loop x y k (n + r*s) a b c

end Dot

def dot (x y : Array Nat) : Nat :=
  Dot.loop x y (min x.size y.size) 0 0 0 0

end WeightedHilbert.Tab
