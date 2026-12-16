import Init

/-!
# A finite counterexample to the proposed constant π

The positions, radii and two shifted coordinates are natural numbers.
We add 2^32 to both the real and the imaginary part of each coefficient.
One positive offset per pair then lets the kernel do the long calculation
entirely with natural numbers. Its cancellation is proved separately.

The prefixed operations Nat.add and Nat.mul avoid type class reduction
on the individual pairs. There is no bounded machine arithmetic.
-/
namespace WeightedHilbert.Example

structure Site where
  x : Nat
  a : Nat
  b : Nat
  r : Nat
  deriving Inhabited

def shift : Nat := 4294967296
def offset : Nat := 295147905179352825856

def entry (p q : Site) : Nat :=
  let d := Nat.sub q.x p.x
  let u := Nat.add (Nat.mul p.a q.b) (Nat.mul (Nat.add p.b q.a) shift)
  let v := Nat.add (Nat.mul p.b q.a) (Nat.mul (Nat.add p.a q.b) shift)
  Nat.div (Nat.mul (Nat.sub (Nat.add (Nat.mul d offset) u) v) 2) d

noncomputable section

def row (p : Site) (L : List Site) : Nat :=
  List.rec 0 (fun q _ t => Nat.add (entry p q) t) L

def cross (L R : List Site) : Nat :=
  List.rec 0 (fun p _ t => Nat.add (row p R) t) L

def score (L : List Site) : Nat :=
  List.rec 0 (fun p R t => Nat.add (row p R) t) L

theorem row_cons (p q : Site) (L : List Site) :
    row p (q::L) = entry p q + row p L := rfl

theorem row_append (p : Site) (L R : List Site) :
    row p (L ++ R) = row p L + row p R := by
  induction L with
  | nil => exact (Nat.zero_add _).symm
  | cons h _ ih => rw [List.cons_append,row_cons,ih,row_cons,Nat.add_assoc]

theorem cross_cons (p : Site) (L R : List Site) :
    cross (p::L) R = row p R + cross L R := rfl

theorem cross_append (L A B : List Site) :
    cross L (A ++ B) = cross L A + cross L B := by
  induction L with
  | nil => rfl
  | cons p _ ih =>
    rw [cross_cons, row_append, ih, cross_cons, cross_cons]
    omega

theorem score_cons (p : Site) (L : List Site) :
    score (p::L) = row p L + score L := rfl

theorem score_append (L R : List Site) :
    score (L ++ R) = score L + cross L R + score R := by
  induction L with
  | nil => exact (Nat.zero_add _).symm
  | cons p _ ih =>
    rw [List.cons_append,score_cons,row_append,ih,score_cons,cross_cons]
    omega

end
end WeightedHilbert.Example
