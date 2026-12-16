import Arithmetic.TabEnds
import Arithmetic.TabLayoutCheck
import Arithmetic.TabIntegralTableData

/-!
# Generating a witness for the ordinary strings

The input is the same four text files as for the Python verification,
plus rational breakpoints. No correctness property of this decoder is
needed. All signs, divisions, order relations, memberships and integral
bounds used for the theorem are separate conditions on the output.

The geometric midpoint of each mesh interval supplies a tentative
exponent. We use integer arithmetic for this proposal so that two
machines produce the same witness.
-/

namespace WeightedHilbert.Tab.Data
open IntCheck

structure Files where
  rows : String
  lists : String
  bases : String
  mesh : String
  grid : String

def lines (s : String) : List String := s.trim.splitOn "\n"
def readN (x : String) : Nat := x.toNat?.getD 0
def numbers (s : String) : Array Nat := ((s.trim.splitOn " ").map readN).toArray

def yKnots (s : String) : List Rat :=
  (lines s).map fun v =>
    let z := numbers v
    (z[0]! : Rat) / z[1]!

def meshPoint (s : String) : Nat × Nat :=
  let w := (s.trim.splitOn " ").toArray
  let u := (w[0]!.splitOn "/").toArray
  (readN u[0]! * V / readN (u.getD 1 "1"), readN w[1]!)

def meshPairs (s : String) : Array (Nat × Nat) := ((lines s).map meshPoint).toArray

def rootIter (x : Nat) : Nat → Nat → Nat
  | 0, r => r
  | k+1, r =>
    let s := (r+x/r)/2
    if s < r then rootIter x k s else r

def midpoint (a b : Nat) : Nat :=
  let x := a*b*2^94
  rootIter x 16 (2^(x.log2/2+1))

def recip (v k : Nat) : Nat :=
  if k ≤ 64 then N^3 / (v+(64-k)*N)^2
  else if 2*v < (k-64)*N then N^3 / ((k-64)*N-v)^2
  else 0

def portion (q : Nat) : Nat → Nat → Nat
  | 0, z => z
  | i+1, z => portion q i (N/(2*i+1)+z*q/N)

def logSmall (a b : Nat) : Nat :=
  let t := (a-b)*N/(a+b)
  let q := t*t/N
  2 * t * portion q 28 0 / N

def logGuess (a b : Nat) : Nat :=
  let j := (a/b).log2
  j * logSmall 2 1 + logSmall a (b*2^j)

def accumulate (v m : Array Nat) (i : Nat) : Nat → Nat → Nat
  | 0, s => s
  | j+1, s =>
    let z := if i = j then s else s + m[j+1]! * v[64+j-i]!
    accumulate v m i j z

def baseValue (v m : Array Nat) : Nat :=
  let i := m[0]!
  let b := accumulate v m i (m.size-1) (N*10^15)
  logGuess (b + m[i+1]!*v[64]!) b

def proposals (basis : Array (Array Nat)) (a b : Nat) : Array Nat :=
  let v := midpoint a b
  let w := (Array.range 128).map (recip v)
  basis.map (baseValue w)

structure Inputs where
  rows : Array (Array Nat)
  lists : Array (Array Nat)
  bounds : Array (Nat × Nat)
  basis : Array (Array Nat)
  Y : List Rat

def decode (f : Files) : Inputs where
  rows := (((lines f.rows).drop 6).map numbers).toArray
  lists := ((lines f.lists).map fun u => (numbers u).extract 4).toArray
  bounds := meshPairs f.mesh
  basis := ((lines f.bases).map numbers).toArray
  Y := yKnots f.grid

def Inputs.ends (d : Inputs) : Array Nat :=
  d.bounds.mapIdx fun j _ => (d.bounds.getD (j+1) (stop,0)).1

def Inputs.heights (d : Inputs) (base : Array (Array Nat)) (w : Array Nat) : List Nat :=
  let i := w[0]!
  (d.bounds.mapIdx fun j p => base[j]![i]! * w[p.2+1]! / U).toList

def Inputs.steps (d : Inputs) : Steps :=
  let b := d.ends
  let base := d.bounds.mapIdx fun j p => proposals d.basis p.1 b[j]!
  let seq := Array.range (d.rows.size/3)
  let ks := seq.map fun i => d.heights base d.rows[3*i+1]!
  let ls := seq.map fun i => d.heights base d.rows[3*i+2]!
  ⟨b.toList,ks,ls⟩

def Inputs.reverse (d : Inputs) : Array Nat :=
  (Array.range (d.rows.size/3)).map fun i => d.rows[3*i]![0]!

def Inputs.prices (d : Inputs) : Array Int :=
  (Array.range (d.rows.size/3)).map fun i => d.rows[3*i]![1]!

structure Pair where
  i : Nat
  j : Nat
  marked : Bool
  skip : Bool

def pairs (rev : Array Nat) (u : Layout.Key × Array Nat) : List Pair :=
  let q := u.1
  let v := u.2
  (List.range (q.n-1)).flatMap fun k =>
    let i := v[k]!
    let j := v[k+1]!
    let m := q.g == k+1
    let a := k == 0 && Layout.oddEnd q.a
    let b := k+2 == q.n && Layout.oddEnd q.b
    [⟨i,j,m,b⟩,⟨rev[j]!,rev[i]!,m,a⟩]

def pairList (all : List Pair) (mark back : Bool) : Array (Nat × Nat) :=
  let ps := all.filterMap fun p =>
    if p.marked == mark && !(back && p.skip) then some (p.i,p.j) else none
  ((ps.mergeSort (fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2))).eraseReps).toArray

def groups (rev : Array Nat) (xs : Array (Array Nat)) : D4Groups :=
  let sites := Layout.orders.zip xs.toList
  let events := sites.flatMap (pairs rev)
  let ends := sites.flatMap fun p =>
    [(p.1.a,p.2[0]!),(p.1.b,rev[p.2.back!]!)]
  let inward := (Array.range 4).map fun a =>
    let t := ends.filterMap fun p => if p.1 == a then some p.2 else none
    t.mergeSort.eraseReps.toArray
  ⟨pairList events false false, pairList events true false,
    pairList events false true, pairList events true true, inward⟩

def flags (n : Nat) (rev : Array Nat) (iv : Array Nat) : Array Bool :=
  iv.foldl (fun t j => t.setIfInBounds rev[j]! true) (Array.replicate n false)

def Inputs.layout (d : Inputs) (A C : Array Int) : Layout :=
  let rev := d.reverse
  let pr := d.prices
  let g := groups rev d.lists
  let l := flags rev.size rev g.inward[1]!
  let flat := flags rev.size rev g.inward.flatten
  let values := (Array.range rev.size).map fun i =>
    let line := (d.rows[3*i]!.extract 2).map Int.ofNat
    (⟨line,l[i]!,pr[i]!-A[i]!⟩ : D4Row)
  ⟨⟨X,values,Z,M,g⟩,pr,A,C,rev,d.lists,flat⟩

end WeightedHilbert.Tab.Data
