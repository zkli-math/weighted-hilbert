/-!
# Whole-interval tests for the finite table

Appendix D.4. Every coefficient is an integer linear form on nine
inputs. The forms depend only on the interval and the type of test.
This module uses only the Lean prelude.
-/
namespace WeightedHilbert.Tab

/-- The interval [a,b], the two sending knots s,t and the two receiving
knots u,v. -/
structure PolyPiece where
  a : Rat
  b : Rat
  s : Rat
  t : Rat
  u : Rat
  v : Rat
  deriving Repr, Inhabited, DecidableEq

/-- Sending data, receiving data and optional constant, then the two
endpoints of each of the chords at 1 and ρ. The sending entries can
also represent the constant and linear terms of an affine allowance. -/
structure PolyVec (α : Type) where
  p0 : α
  p1 : α
  b0 : α
  b1 : α
  d : α
  j0 : α
  j1 : α
  k0 : α
  k1 : α
  deriving Repr, Inhabited, DecidableEq

/-- Entries through d are in units of 10⁻¹³. The four J entries are in
units of 2⁻⁷⁴. -/
abbrev PolyData := PolyVec Int

/-- The two forward formulas, the two ways of evaluating a backward
slide and the affine allowance. The Boolean indicates whether the two
chords must be mixed. -/
inductive PolyMode where
  | front (h : Rat)
  | cap
  | edge (h : Rat) (mix : Bool)
  | knot (x : Rat) (mix : Bool)
  | plain (mix : Bool)
  deriving Repr, Inhabited, DecidableEq

def PolyVec.map {α β : Type} (f : α → β) (x : PolyVec α) : PolyVec β :=
  ⟨f x.p0, f x.p1, f x.b0, f x.b1, f x.d, f x.j0, f x.j1, f x.k0, f x.k1⟩

def PolyData.dot (m x : PolyData) : Int :=
  m.p0*x.p0 + m.p1*x.p1 + m.b0*x.b0 + m.b1*x.b1 + m.d*x.d +
  m.j0*x.j0 + m.j1*x.j1 + m.k0*x.k0 + m.k1*x.k1

/-- Reuse a single list of linear forms on all the rows of one type. -/
def polyCheck (forms : List PolyData) (x : PolyData) : Bool :=
  forms.all fun m => decide (0 ≤ m.dot x)

namespace Poly

/-- Coefficients of λ and μ, with λ+μ=1 and y=aλ+bμ. -/
structure Lin where
  left : Rat
  right : Rat
  deriving Repr, Inhabited

def Lin.scale (c : Rat) (u : Lin) : Lin := ⟨c*u.left, c*u.right⟩
def Lin.add (u v : Lin) : Lin := ⟨u.left+v.left, u.right+v.right⟩
def Lin.sub (u v : Lin) : Lin := ⟨u.left-v.left, u.right-v.right⟩
def Lin.div (u : Lin) (c : Rat) : Lin := ⟨u.left/c, u.right/c⟩

def L : Lin := ⟨1,0⟩
def R : Lin := ⟨0,1⟩
def V : Lin := ⟨1,1⟩
def Y (p : PolyPiece) : Lin := ⟨p.a,p.b⟩
def T (p : PolyPiece) : Lin := V.add (Y p)

/-- Multiply a homogeneous polynomial by a linear factor. In increasing
order of the power of μ, each coefficient receives two contributions.
The first comes from the previous coefficient, carried in c. -/
def times (u : Lin) (c : Rat) : List Rat → List Rat
  | [] => [c]
  | a :: as => (c + u.left*a) :: times u (u.right*a) as

def expand (c : Rat) : List Lin → List Rat
  | [] => [c]
  | u :: us => times u 0 (expand c us)

/-- Sending weights before the common factors are attached. -/
def send (p : PolyPiece) (m : PolyMode) : Lin × Lin :=
  let pair := fun g x : Lin =>
    (((g.scale p.t).sub x).div (p.t-p.s), (x.sub (g.scale p.s)).div (p.t-p.s))
  match m with
  | .front h => pair (V.sub ((Y p).scale (1-h))) ((Y p).scale h)
  | .cap => pair V (V.div 2)
  | .edge h _ => pair V ((Y p).div h)
  | .knot x _ => pair V (V.scale x)
  | .plain _ => (V,Y p)

/-- The coefficient of the chord at ρ. At q=1 or where both chords
agree we use zero. -/
def mix (p : PolyPiece) (m : PolyMode) : Lin :=
  let weight := fun z : Lin => (z.sub (Y p)).div (1/(23/32)-1)
  match m with
  | .edge h true => weight ((Y p).div h)
  | .knot x true => weight (V.scale x)
  | .plain true => weight V
  | _ => ⟨0,0⟩

/-- Extra factors clearing the forward denominator, or moving the
factor 2(1-y) to the left in the capped comparison. -/
def extra (p : PolyPiece) (m : PolyMode) : List Lin :=
  match m with
  | .front h =>
    let g := V.sub ((Y p).scale (1-h))
    [g,g]
  | .cap => [(V.sub (Y p)).scale 2]
  | _ => []

def pad (m : PolyMode) : List Lin :=
  match m with
  | .front _ => [V,V]
  | .cap => [V]
  | _ => []

/-- Columns of the coefficient matrix. Each column is a product of
at most six linear forms, including powers of V=λ+μ. -/
def columns (p : PolyPiece) (m : PolyMode) : PolyVec (List Rat) :=
  let e := extra p m
  let t := T p
  let (s₀,s₁) := send p m
  let source := fun s => expand (1/10^13) (s :: V :: t :: t :: pad m)
  let target := fun s => expand (-1/10^13) (s :: V :: V :: V :: e)
  let passing := fun s z => expand (-1/2^74) (s :: z :: t :: t :: e)
  let k := mix p m
  let j := (Y p).sub k
  ⟨source s₀, source s₁,
    target (((t.scale p.v).sub (Y p)).div (p.v-p.u)),
    target (((Y p).sub (t.scale p.u)).div (p.v-p.u)),
    expand (-1/10^13) (V :: V :: t :: t :: e),
    passing j L, passing j R, passing k L, passing k R⟩

def row (cols : PolyVec (List Rat)) (i : Nat) : PolyVec Rat :=
  cols.map fun xs => xs[i]?.getD 0

/-- A common positive denominator for one row. -/
def denom (v : PolyVec Rat) : Nat :=
  Nat.lcm v.p0.den (Nat.lcm v.p1.den (Nat.lcm v.b0.den (Nat.lcm v.b1.den
    (Nat.lcm v.d.den (Nat.lcm v.j0.den (Nat.lcm v.j1.den (Nat.lcm v.k0.den v.k1.den)))))))

def integralRow (v : PolyVec Rat) : PolyData :=
  let n := denom v
  v.map fun x => x.num * ((n / x.den : Nat) : Int)

end Poly

/-- Four, five or six is the homogeneous degree, giving five to seven
integer tests per row of data. -/
def polyForms (p : PolyPiece) (m : PolyMode) : List PolyData :=
  let cols := Poly.columns p m
  (List.range cols.p0.length).map fun i => Poly.integralRow (Poly.row cols i)

end WeightedHilbert.Tab
