import WeightedHilbert.AlgebraicCells
import Arithmetic.PencilInteger

/-!
# Integer tests for the parameter intervals

Write 2000t = u and 20000000X = 63162267 + v. Multiply the bordered
matrix by 20000000 times the common multiple in PencilInteger. It then
has the form A + uD + vE, where D and E are diagonal. For a proposed
array U we compute U* A U, U* D U and U* E U over the Gaussian integers.
For each row i we compare the diagonal in U* D U with three errors.
-/
namespace WeightedHilbert.Cells
open Pencil

abbrev Seeds := List (List GI)
abbrev Column := Nat → GI

noncomputable section

def item {α : Type} (z : α) (v : List α) (k : Nat) : α :=
  (Nat.rec (motive := fun _ => List α) v (fun _ t => t.tail) k).headD z

def seed (V : Seeds) (j k : Nat) : GI := item (0,0) (item [] V j) k
def add (p q : GI) : GI := (p.1 + q.1, p.2 + q.2)
def scale (c : Int) (p : GI) : GI := (c * p.1, c * p.2)
def mul (p q : GI) : GI := (p.1*q.1 - p.2*q.2, p.1*q.2 + p.2*q.1)
def bar (p : GI) : GI := (p.1, -p.2)

def total (f : Nat → GI) (n : Nat) : GI :=
  Nat.rec (0,0) (fun j s => add s (f j)) n

def sumZ (f : Nat → Int) (n : Nat) : Int :=
  Nat.rec 0 (fun j s => s + f j) n

def H := 20000000 * multiple

def base (n j k : Nat) : GI :=
  if j = n then (if k = n then 0 else H, 0)
  else if k = n then (H,0)
  else (if j = k then 63162267 * multiple else 0,
    -20000000 * (multiple/((j:Int)-k)))

def slope (n j : Nat) : Int :=
  if j = n then 10000*multiple*((n:Int)+1)
  else -10000*(multiple/((j:Int)+1) + multiple/((n:Int)-j))

def weight (n j : Nat) : Int := if j = n then 0 else multiple

def action (n : Nat) (v : Column) (j : Nat) : GI :=
  total (fun k => mul (base n j k) (v k)) (n+1)

def inner (n : Nat) (v w : Column) : GI :=
  total (fun j => mul (bar (v j)) (w j)) (n+1)

def C (n : Nat) (V : Seeds) (i j : Nat) : GI :=
  inner n (action n (seed V i)) (seed V j)

def T (n : Nat) (V : Seeds) (i j : Nat) : GI :=
  inner n (fun k => scale (slope n k) (seed V i k)) (seed V j)

def S (n : Nat) (V : Seeds) (i j : Nat) : GI :=
  inner n (fun k => scale (weight n k) (seed V i k)) (seed V j)

def cell (n i : Nat) := (Algebraic.cells n)[i]!
def mid (n i : Nat) : Int := 2*(cell n i : Int)+1

def error (n : Nat) (V : Seeds) (i j : Nat) : Int :=
  ((C n V i j).1 + mid n i * (T n V i j).1).natAbs +
    ((S n V i j).1.natAbs : Int) +
    if i = j then 0 else ((T n V i j).1.natAbs : Int)

def real (n : Nat) (V : Seeds) (i j : Nat) : Bool :=
  decide ((C n V i j).2 = 0 ∧ (T n V i j).2 = 0 ∧ (S n V i j).2 = 0)

def check (n : Nat) (V : Seeds) (i : Nat) : Bool :=
  (List.range (n+1)).all (real n V i) &&
    decide (sumZ (error n V i) (n+1) < ((T n V i i).1.natAbs : Int))

end
end WeightedHilbert.Cells
