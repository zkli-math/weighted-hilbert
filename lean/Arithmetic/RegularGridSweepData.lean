import Arithmetic.RegularGridDotData
import Arithmetic.RegularConstants

/-!
# The regular-profile sweep

The mesh generators propose parameter intervals and windows of successor
intervals. The checker verifies the endpoints, coverage and arithmetic.
Each length retains only the immediately preceding row of price enclosures.
-/
namespace WeightedHilbert.RegularGrid

open Regular (DBox)

structure Cell where
  l : Rat
  r : Rat
  first : Nat
  last : Nat
  deriving Inhabited, Repr

def argQ (x : Rat) : Rat := x / (1+x)
def weightQ (x : Rat) : Rat := 1 / (1+x)
def weightBox (l r : Rat) : Box := spanQ (weightQ r) (weightQ l)

/-- The first segment is uniform in y. For the others we divide each
[2^j, 2^(j+1)] in the variable 1/y. The calculation uses m = 64.
The number of pieces on these eight segments is a multiple of m,
as indicated below. Coverage and all cuts are checked by the tests. -/
def nodes (m : Nat) : Array Rat :=
  let len := 5*m/2
  let initial := (Array.range (len+1)).map fun (i : Nat) => (i : Rat) / ((256 * len : Nat) : Rat)
  let counts := #[2*m, 2*m, m, 2*m, 8*m, 4*m, m, 2*m]
  (Array.range 8).foldl (fun old j =>
    let q := counts[7-j]!
    old ++ (Array.range q).map (fun i => (q:Rat) / (((2*q-1-i)*2^(7-j):Nat):Rat))) initial

def searchPoint (X : Array Rat) (x : Rat) (strict : Bool) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    let mid := (lo+hi+1)/2
    let y := X[mid]!
    if (if strict then y < x else y ≤ x) then searchPoint X x strict fuel mid hi
    else searchPoint X x strict fuel lo (mid-1)

def meshCell (X : Array Rat) (k : Nat) : Cell :=
  let l := X[k]!
  let r := X[k+1]!
  let hi := X.size - 2
  ⟨l,r,searchPoint X (argQ l) false 24 0 hi, searchPoint X (argQ r) true 24 0 hi⟩

def mesh (m : Nat) : Array Cell :=
  let X := nodes m
  (Array.range (X.size-1)).map (meshCell X)

def cellOK (Y : Array Cell) (k : Nat) : Bool :=
  let a := Y[k]!
  decide (0 ≤ a.l ∧ a.l < a.r ∧ a.r ≤ 1 ∧
    (a.r ≤ 1/200 ∨ 1/200 ≤ a.l) ∧
    (k+1 = Y.size ∨ a.r = Y[k+1]!.l) ∧
    a.first ≤ a.last ∧ a.last < Y.size ∧
    Y[a.first]!.l ≤ argQ a.l ∧ argQ a.r ≤ Y[a.last]!.r)

def meshOK (Y : Array Cell) : Bool :=
  decide (0 < Y.size ∧ Y[0]!.l = 0 ∧ Y[Y.size-1]!.r = 1) &&
    (Array.range Y.size).all (cellOK Y)

structure Panel where
  cell : Cell
  ker : Kernels
  y : Box
  w : Box
  lower : Box
  ok : Bool
  deriving Inhabited

def panel (a : Cell) : Panel :=
  let V := vectors a.l a.r
  let low := if 1/200 ≤ a.l then Regular.entrance a.l a.r else 0
  ⟨a,V,spanQ a.l a.r,weightBox a.l a.r,low,V.ok && vGrid.all (cutOK a.l a.r)⟩

def precompute (Y : Array Cell) : Array Panel := Y.map panel

def setupOK (Y : Array Cell) (G : Array Panel) : Bool :=
  meshOK Y && baseSaving.ok && unitShift.ok && G.all (·.ok)

structure Price where
  off : Box
  der : Box
  deriving Inhabited, Repr

def terminal : Price := ⟨0,0⟩

def merge (x y : Price) : Price := ⟨x.off.hull y.off,x.der.hull y.der⟩

def windowAux (T : Array Price) (f : Nat) : Nat → Price
  | 0 => T[f]!
  | j+1 => merge (windowAux T f j) T[f+(j+1)]!

def window (T : Array Price) (a : Cell) : Price := windowAux T a.first (a.last-a.first)

def update (Y W : Box) (H : Integrals) (p : Price) : Price :=
  ⟨Y * (H.J - DBox * W) + p.off * W,
    H.E - (DBox+p.off)*W*W + p.der*W*W*W⟩

def smoothOK (Y : Box) (last : Bool) (H : Integrals) (p : Price) : Bool :=
  let P := DBox + p.off
  decide (0 ≤ (P - (1-Y)*p.der + boxQ (3/4)).lo ∧
    (boxQ (1/1000000)).hi ≤ p.der.lo + H.save.lo ∧
    (last = true → (boxQ (11/2)).hi < P.lo))

def entryOK (a : Cell) (low : Box) (p : Price) : Bool :=
  let P := DBox + p.off
  decide ((1/200 ≤ a.l → P.hi ≤ low.lo) ∧ (a.r = 1 → P.hi ≤ Regular.limitOne.lo))

structure Model where
  n : Nat
  bm : Array Box
  C : Array Prepared
  S : Array Box
  deriving Inhabited

def model (n : Nat) (bm : Array Box) (A : Array (Array Box.Triple)) : Model :=
  let C := cache A
  ⟨n,bm,C,shifts C⟩

def baseOK (M : Model) : Bool :=
  allValid M.C && (Array.range (M.n - 1)).all fun i =>
    decide ((boxQ (3/4)).hi < (saved baseSaving M.C[i]!).lo)

def cost (M : Model) (i : Nat) (g : Panel) : Integrals :=
  integrals M.n M.bm i g.cell.l g.cell.r M.C M.S g.ker

def compute (M : Model) (i : Nat) (T : Array Price) (g : Panel) : Price × Bool :=
  let H := cost M i g
  let p := update g.y g.w H (window T g.cell)
  let good := if i = 0 then entryOK g.cell g.lower p
    else smoothOK g.y (decide (g.cell.r = 1)) H p
  (p,H.ok && good)

structure State where
  prices : Array Price
  ok : Bool
  deriving Inhabited

def advance (M : Model) (G : Array Panel) (i : Nat) (s : State) : State :=
  let X := G.map (compute M i s.prices)
  ⟨X.map Prod.fst,s.ok && X.all Prod.snd⟩

def sweep (M : Model) (G : Array Panel) : Nat → State
  | 0 => ⟨Array.replicate G.size terminal,true⟩
  | k+1 => advance M G (M.n-(k+1)) (sweep M G k)

/-- The moment table and parameter panels can be shared with other tests. -/
def c3Check (G : Array Panel) (n : Nat) (bm : Array Box)
    (A : Array (Array Box.Triple)) : Bool :=
  let M := model n bm A
  baseOK M && (sweep M G n).ok

end WeightedHilbert.RegularGrid
