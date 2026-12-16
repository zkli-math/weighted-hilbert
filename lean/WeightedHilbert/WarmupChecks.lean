import WeightedHilbert.WarmupArithmetic

/-!
# Integer checks for the finite partition in Appendix B

A row holds its right endpoint, the numerator and denominator of g, and
upper estimates of log(1+g) and log(1+1/g). Endpoints are integers in
units of 2⁻²³. A grid node is a rational point in the y variable.
-/
namespace WeightedHilbert.Warmup

structure Cell where
  r : ℕ
  n : ℕ
  d : ℕ
  f : ℕ
  k : ℕ

structure Node where
  n : ℕ
  d : ℕ

def V : ℕ := 8388608
def start : ℕ := 64
def stop : ℕ := 274877906944

def valid (l : ℕ) (c : Cell) : Bool :=
  decide (0 < l) && decide (l < c.r) && decide (0 < c.n) && decide (0 < c.d) &&
    logOK c.n c.d c.f && logOK c.d c.n c.k

def cellsOK : ℕ → List Cell → Bool
  | l, [] => decide (l = stop)
  | l, c::cs => valid l c && cellsOK c.r cs

def aBound : ℕ → List Cell → ℕ
  | _, [] => 0
  | l, c::cs => roundUp c.f (V*(c.r-l)) (l*c.r) + aBound c.r cs

def kernPlus (l r k : ℕ) (y : Node) : ℕ :=
  roundUp k ((r-l)*V*y.d^2) ((y.d*V+y.n*l)*(y.d*V+y.n*r))

def kernMinus (l r k : ℕ) (y : Node) : ℕ :=
  if 2*y.n*r ≤ y.d*V then
    roundUp k ((r-l)*V*y.d^2) ((y.d*V-y.n*l)*(y.d*V-y.n*r))
  else if 2*y.n*l ≤ y.d*V then
    roundUp k ((y.d*V-2*y.n*l)*y.d) (y.n*(y.d*V-y.n*l))
  else 0

def jBound (y : Node) : ℕ → List Cell → ℕ
  | _, [] => 0
  | l, c::cs => kernPlus l c.r c.k y + kernMinus l c.r c.k y + jBound y c.r cs

def noCut (a b : Node) (l r : ℕ) : Bool :=
  decide (2*b.n*r ≤ b.d*V) ||
    (decide (a.d*V ≤ 2*a.n*r) && decide (2*b.n*l ≤ b.d*V)) ||
    decide (a.d*V ≤ 2*a.n*l)

def spanOK (a b : Node) : ℕ → List Cell → Bool
  | _, [] => true
  | l, c::cs => noCut a b l c.r && spanOK a b c.r cs

/-- Verify the tangent bound at the first endpoint of the ordered pair. -/
def tangentOK (cs : List Cell) (a b : Node) : Bool :=
  decide ((2*a.d*b.d + a.n*b.d + b.n*a.d)^2 * (1250000000 + jBound a start cs) ≤
    (4*5707000000000)*(b.d+b.n)*b.d*a.d^2)

def pieceOK (cs : List Cell) (a b : Node) : Bool :=
  decide (0 < b.d) && spanOK a b start cs && tangentOK cs a b && tangentOK cs b a

def gridOK (cs : List Cell) : Node → List Node → Bool
  | a, [] => decide (a.d ≤ a.n)
  | a, b::bs => pieceOK cs a b && gridOK cs b bs

end WeightedHilbert.Warmup
