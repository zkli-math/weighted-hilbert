import Arithmetic.Box
import Arithmetic.RegularEntrancePolynomial
import Arithmetic.RegularMomentEdges

/-!
# Interval computation for the small entrance

The input consists of the mass array and the two cell integrals per
ray in Appendix C.1. Each ray is scanned once. Its five coefficients
are then reused in every piece of the entrance interval.
-/
namespace WeightedHilbert.RegularEntrance

def total (n : Nat) (f : Nat → Box) : Box :=
  (List.range n).foldl (fun s i => s + f i) 0

structure Truncated where
  zero : Box
  first : Box
  deriving Inhabited, Repr

def pointBox (k : Nat) : Box := Box.rat (RegularMoment.edge k) 32

def truncated (L R : Nat → Nat → Box) (i : Nat) : Truncated :=
  ⟨total 608 (fun k => L i k + R i k),
   total 608 (fun k => pointBox k * L i k + pointBox (k+1) * R i k)⟩

def massTotal (n : Nat) (bm : Array Box) : Box := total n (fun i => bm[i]!)

structure Numbers where
  B : Box
  C : Box
  T : Box
  deriving Inhabited, Repr

def values (M m : Box) (s t : Truncated) : Numbers :=
  let V : Int := 2^18
  ⟨s.zero + t.zero + Box.rat 2 V * m + (Box.rat 2 (3*V^3) * m * M).err,
   2 * (t.first - s.first) + (Box.rat 2 (V^2) * m * M).err,
   Box.rat 20 3 * m * M⟩

def numbers (n : Nat) (bm : Array Box) (L R : Nat → Nat → Box) : Array Numbers :=
  let M := massTotal n bm
  let s := Array.ofFn fun i : Fin n => truncated L R i.val
  Array.ofFn fun i : Fin n => values M bm[i.val]! s[i.val]! s[i.rev.val]!

def polynomials (n : Nat) (r : Array Numbers) : Array (Quartic Box) :=
  Array.ofFn fun i : Fin n =>
    let t := r[i.val]!
    coefficients (n : Box) (i.val : Box) t.B t.C t.T

def cell (pieces k : Nat) : Box :=
  (Box.rat k (200*pieces)).hull (Box.rat (k+1) (200*pieces))

def denominator (i : Nat) (y : Box) : Box := (1 + (i : Box)*y)^5

def evaluate (n : Nat) (p : Array (Quartic Box)) (y : Box) : Box :=
  total n fun i => p[i]!.eval y / denominator i y

def pieceOK (n : Nat) (p : Array (Quartic Box)) (y : Box) : Bool :=
  (List.range n).all (fun i => decide (0 < (denominator i y).lo)) &&
    decide ((evaluate n p y).hi < -500*Box.S)

def checkPolynomials (n : Nat) (p : Array (Quartic Box)) (pieces : Nat) : Bool :=
  decide (0 < pieces) && (List.range pieces).all (fun k => pieceOK n p (cell pieces k))

/-- An optional subdivision test for the expansion in secondary/README.md. -/
def check (n : Nat) (bm : Array Box) (L R : Nat → Nat → Box) (pieces : Nat := 200) : Bool :=
  checkPolynomials n (polynomials n (numbers n bm L R)) pieces

end WeightedHilbert.RegularEntrance
