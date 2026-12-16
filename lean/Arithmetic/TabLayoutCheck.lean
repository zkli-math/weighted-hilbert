import Arithmetic.TabLayout

/-!
# Integer and list comparisons in Appendix D.1–2

Every adjacent pair is sought in a group of checked polynomial tests.
The lookup index is used only to shorten the search. Each match checks
the full ordered pair in the actual group array.
-/
namespace WeightedHilbert.Tab.Layout

abbrev Jobs := Array (Nat × Nat)
abbrev Lookup := Array (List Nat)

def bucket (n : Nat) (g : Jobs) : Lookup :=
  (List.range g.size).foldl
    (fun r k => r.modify g[k]!.1 (k :: ·)) (Array.replicate n [])

def hit (w : Lookup) (g : Jobs) (i j : Nat) : Bool :=
  w[i]!.any fun k => decide (k < g.size ∧ g[k]! = (i,j))

structure Search where
  f1 : Lookup
  fη : Lookup
  b1 : Lookup
  bη : Lookup

def search (d : Layout) : Search :=
  ⟨bucket d.rows.size d.groups.front1,bucket d.rows.size d.groups.frontη,
    bucket d.rows.size d.groups.back1,bucket d.rows.size d.groups.backη⟩

/-- The cost at y=1 in units of 1/(10¹³·2⁷⁴). -/
def firstCost (d : Layout) (J : D4Values) (j : Nat) : Int :=
  10000000000000 * J[j]!.1 + 2^73 * d.rows[j]!.V.back!

def feeOne (d : Layout) (i : Nat) (x : Int) : Bool :=
  decide (x ≤ (d.price[i]!-d.A[i]!) * 2^74)

def feeRho (d : Layout) (i : Nat) (x : Int) : Bool :=
  decide (23*x ≤ 32*(d.price[i]!-d.C[i]!) * 2^74)

/-- At η the interpolation weights on the two stopping charges are
112/135 and 23/135. -/
def feeEta (d : Layout) (i : Nat) (x : Int) : Bool :=
  decide (15*135*x ≤ 16*(135*d.price[i]!-112*d.A[i]!-23*d.C[i]!) * 2^74)

def compare (d : Layout) (J : D4Values) (w : Search) (i j : Nat)
    (marked forced skip : Bool) : Bool :=
  let x := d.firstCost J j
  (forced || d.feeRho i x) &&
  if marked then
    d.feeEta i x && hit w.fη d.groups.frontη i j && (skip || hit w.bη d.groups.backη i j)
  else
    d.feeOne i x && hit w.f1 d.groups.front1 i j && (skip || hit w.b1 d.groups.back1 i j)

def capCheck (d : Layout) (a : Nat) (x : Int) : Bool :=
  decide ((a = 0 → 3*(x:Rat) ≤ 16*2^74*d.M[1]!) ∧
    (a = 2 → 23*(x:Rat) ≤ 32*2^74*d.M[3]!))

/-- j denotes the inward ray. Its reverse is the outward ray. -/
def endCheck (d : Layout) (J : D4Values) (a j : Nat) : Bool :=
  let i := d.rev[j]!
  d.flat[i]! && d.groups.inward[a]!.contains j &&
  decide (d.rows[i]!.lifted = decide (a = 1) ∧ d.rows[i]!.V = d.Z[a]! ∧
    d.M[a]! ≤ (d.rows[i]!.allow : Rat)) &&
  d.capCheck a (d.firstCost J j)

structure Key where
  n : Nat
  a : Nat
  b : Nat
  g : Nat
  deriving Inhabited, Repr

def oddEnd (a : Nat) : Bool := decide (a = 1 ∨ a = 3)

def marks (n a b : Nat) : List Nat :=
  if a = 0 ∧ b = 0 ∧ 33 ≤ n ∧ n ≤ 55 then List.range' 1 (n-1) else [0]

def orders : List Key :=
  (List.range' 1 62).flatMap fun n =>
    (List.range 4).flatMap fun a =>
      (List.range 4).flatMap fun b =>
        if n = 1 ∧ oddEnd a ∧ oddEnd b then [] else
          (marks n a b).map fun g => ⟨n,a,b,g⟩

def siteCheck (d : Layout) (J : D4Values) (w : Search) (u : Key)
    (xs : Array Nat) (k : Nat) : Bool :=
  let i := xs[k]!
  decide (i < d.rows.size) &&
  (if k = 0 then d.endCheck J u.a i else true) &&
  (if k+1 = u.n then d.endCheck J u.b d.rev[i]! else true) &&
  if k+1 < u.n then
    let j := xs[k+1]!
    let m := decide (u.g = k+1)
    let f := decide (k = 0) && oddEnd u.a
    let b := decide (k+2 = u.n) && oddEnd u.b
    d.compare J w i j m f b && d.compare J w d.rev[j]! d.rev[i]! m b f
  else true

def listCheck (d : Layout) (J : D4Values) (w : Search) (u : Key) (xs : Array Nat) : Bool :=
  decide (xs.size = u.n ∧ (u.n = 62 → xs[30]! = xs[31]!)) &&
  (List.range u.n).all (d.siteCheck J w u xs)

def listsCheck (d : Layout) (J : D4Values) : Bool :=
  let w := d.search
  decide (d.lists.size = orders.length ∧ J.size = d.rows.size) &&
  orders.zipIdx.all fun e => d.listCheck J w e.1 d.lists[e.2]!

def sizes (d : Layout) : Bool :=
  decide (d.Z.size = 4 ∧ d.M.size = 4 ∧ d.groups.inward.size = 4 ∧
    d.price.size = d.rows.size ∧ d.A.size = d.rows.size ∧ d.C.size = d.rows.size ∧
    d.rev.size = d.rows.size ∧ d.flat.size = d.rows.size)

def rowCheck (d : Layout) (i : Nat) : Bool :=
  let j := d.rev[i]!
  decide (j < d.rows.size ∧ d.rev[j]! = i ∧
    d.price[i]! + d.price[j]! ≤ 2*99215055000000 ∧
    d.rows[i]!.allow = d.price[i]! - d.A[i]!)

def commonCheck (d : Layout) : Bool :=
  d.sizes && decide (d.M[0]! = 60600957202895 ∧ d.M[2]! = (d.M[2]!.num : Rat)) &&
  d.Z[0]!.toList.all (fun v => decide (v = 60600957202895)) &&
  d.X.all (fun x => decide (0 ≤ x ∧ x ≤ 1/2))

end WeightedHilbert.Tab.Layout
