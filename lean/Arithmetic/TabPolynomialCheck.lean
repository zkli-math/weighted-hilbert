import Arithmetic.TabPolynomialGroups

/-!
# Executable interval coverage for Appendix D.4

The grid is supplied as rational numbers. For every interval we check
that all target arguments and all required sending arguments stay within
the selected affine segments. Each shape is expanded once and used for
its whole group of rows. A traversal retains only the two adjacent arrays
of rounded integral values.
-/
namespace WeightedHilbert.Tab
namespace D4

structure Cell where
  a : Rat
  b : Rat
  A : D4Values
  B : D4Values
  deriving Inhabited

def Cell.ok (c : Cell) : Bool :=
  decide (0 ≤ c.a ∧ c.a < c.b ∧ c.b ≤ 1 ∧ (c.b ≤ 1/999 ∨ 1/999 ≤ c.a))

/-- The equal-index case is the extension by a constant beyond 1/2. -/
structure Span where
  i : Nat
  j : Nat
  l : Rat
  r : Rat
  deriving Inhabited, Repr

def Span.pick (X : List Rat) (a : Rat) : Span :=
  let i := X.findIdx (fun z => decide (a < z)) - 1
  if i+1 < X.length then ⟨i,i+1,X[i]!,X[i+1]!⟩ else ⟨i,i,1/2,1⟩

def Span.fits (s : Span) (X : List Rat) (a b : Rat) : Bool :=
  decide (s.i < X.length ∧ s.l = X[s.i]! ∧ s.l ≤ a ∧ b ≤ s.r ∧
    ((s.j = s.i+1 ∧ s.j < X.length ∧ s.r = X[s.j]!) ∨
     (s.j = s.i ∧ s.l = 1/2 ∧ s.r = 1)))

def src (m : PolyMode) (y : Rat) : Rat :=
  match m with
  | .front g => g*y/(1-(1-g)*y)
  | .cap => 1/2
  | .edge g _ => y/g
  | .knot x _ => x
  | .plain _ => 0

def tgt (y : Rat) : Rat := y/(1+y)

structure Job where
  V : Array Int
  index : Nat
  d : Int
  e : Int
  deriving Inhabited

def internal (d : D4Input) (ij : Nat × Nat) : Job :=
  let row := d.rows[ij.1]!
  ⟨row.V,ij.2,row.allow,0⟩

def enter (d : D4Input) (z : Nat) (p q : Int) (j : Nat) : Job :=
  ⟨d.Z[z]!,j,p,q⟩

def piece (c : Cell) (s t : Span) : PolyPiece := ⟨c.a,c.b,s.l,s.r,t.l,t.r⟩

def first (m : PolyMode) : Bool :=
  match m with
  | .plain _ => true
  | _ => false

def data (d : D4Input) (c : Cell) (s t : Span) (plain left : Bool) (u : Job) : PolyData :=
  let j := u.index
  let r := d.rows[j]!
  let a := c.A[j]!
  let b := c.B[j]!
  let raised := left && r.lifted
  ⟨if plain then u.d else u.V[s.i]!, if plain then u.e else u.V[s.j]!,
    if raised then 0 else r.V[t.i]!, if raised then 0 else r.V[t.j]!,
    if raised then 60600957202895 else 0, a.1,b.1,a.2,b.2⟩

def test {α : Type} (d : D4Input) (c : Cell) (jobs : Array α) (f : α → Job)
    (m : PolyMode) : Bool :=
  let s := Span.pick d.X (src m c.a)
  let t := Span.pick d.X (tgt c.a)
  let plain := first m
  let left := decide (c.b ≤ 1/999)
  s.fits d.X (src m c.a) (src m c.b) &&
    t.fits d.X (tgt c.a) (tgt c.b) &&
      let forms := polyForms (piece c s t) m
      jobs.all fun i => polyCheck forms (data d c s t plain left (f i))

def front (d : D4Input) (c : Cell) (jobs : Array (Nat × Nat)) (g : Rat) : Bool :=
  (if c.a < 1/(1+g) then test d c jobs (internal d) (.front g) else true) &&
  (if 1/(1+g) < c.b then test d c jobs (internal d) .cap else true)

def back {α : Type} (d : D4Input) (c : Cell) (jobs : Array α) (f : α → Job)
    (l h : Rat) (mix : Bool) : Bool :=
  (if l < c.b ∧ c.a < h then test d c jobs f (.plain mix) else true) &&
  (if c.a < l/2 then test d c jobs f (.edge l mix) else true) &&
  (if c.a < h/2 then test d c jobs f (.edge h mix) else true) &&
  d.X.all (fun x =>
    if l*x < c.b ∧ c.a < h*x then test d c jobs f (.knot x mix) else true)

/-- A complete set of interval tests. The first two groups with
fixed receiving ratio differ only in the maximal sending ratio. -/
def batch (d : D4Input) (c : Cell) : Bool :=
  c.ok &&
  front d c d.groups.front1 1 &&
  front d c d.groups.frontη (15/16) &&
  back d c d.groups.back1 (internal d) (23/32) 1 true &&
  back d c d.groups.backη (internal d) (23/32) (15/16) true &&
  test d c d.groups.inward[0]! (enter d 1 0 0) (.front (3/16)) &&
  (if c.a < 3/16 then
    test d c d.groups.inward[1]! (enter d 0 60600957202895 (-100)) (.plain false) else true) &&
  test d c d.groups.inward[2]! (enter d 3 0 0) (.front (23/32)) &&
  back d c d.groups.inward[3]! (enter d 2 d.M[2]!.num 0) (3/16) (23/32) false

def traverse (d : D4Input) (J : Rat → D4Values) (a : Rat) (A : D4Values) : List Rat → Bool
  | [] => decide (a = 1)
  | b::ys =>
    let B := J b
    batch d ⟨a,b,A,B⟩ && traverse d J b B ys

end D4

def d4Check (d : D4Input) (Y : List Rat) (J : Rat → D4Values) : Bool :=
  match Y with
  | [] => false
  | a::ys => decide (a = 0) && D4.traverse d J a (J a) ys

end WeightedHilbert.Tab
