import WeightedHilbert.BearingData
import WeightedHilbert.RegularExact
/-!
# Geometry and probabilities on one almost equally spaced row

The quantities left and right are the endpoints of the occupied interval.
They are one unit h beyond the outermost sites. From an exterior site
only the sum of the passing exponents occurs.
-/
noncomputable section
open MeasureTheory Finset
namespace WeightedHilbert.Bearing
open Profile
open scoped Classical

structure Row (k : ℕ) where
  x : Fin k → ℝ
  h : ℝ
  left : ℝ
  right : ℝ
  err : ℝ

variable {k l n : ℕ} {b : Fin n → ℝ}

structure Sound (A : Row k) : Prop where
  active : k = 42 ∨ k = 43
  hp : 0 < A.h
  nn : 0 ≤ A.err
  small : A.err ≤ 1/10^6
  lo : ∀ i, A.left + A.h ≤ A.x i
  hi : ∀ i, A.x i ≤ A.right - A.h
  sep : ∀ i j, i < j → A.h ≤ A.x j - A.x i
  step : ∀ i j, i.val + 1 = j.val → A.x j - A.x i ≤ 2*A.h
  grid : ∀ i, |A.x i - (A.left + A.h * WeightedHilbert.grid k i)| ≤ 100000*A.err*A.h
  extent : |A.right - A.left - A.h*((k:ℝ)+1)| ≤ 100000*A.err*A.h

def radius (B : Block b) : ℝ :=
  univ.inf' (show (univ : Finset (Fin B.len)).Nonempty from
    ⟨⟨0, by have := B.active; omega⟩, mem_univ _⟩) (fun i => b (B.site i))

def row (x : Fin n → ℝ) (B : Block b) : Row B.len where
  x i := x (B.site i)
  h := radius B
  left := x B.first - radius B
  right := x B.last + radius B
  err := errB x B

def dist (A : Row k) (B : Row l) :=
  A.h + B.h + max (A.left - B.right) (B.left - A.right)

def apart (A : Row k) (B : Row l) := A.right ≤ B.left ∨ B.right ≤ A.left

def tax (A : Row k) (B : Row l) :=
  B.h * A.h^3 / (dist A B)^4 + A.err * (B.h*A.h / (dist A B)^2)

def chargeB (x : Fin n → ℝ) (s : Finset (Block b)) (B : Block b) :=
  errB x B + ∑ A ∈ s.erase B, tax (row x A) (row x B)

structure Layout (x b : Fin n → ℝ) (s : Finset (Block b)) : Prop where
  regular : ∀ B ∈ s, Sound (row x B)
  range : ∀ B ∈ s, ∀ i, radius B ≤ b (B.site i) ∧
    b (B.site i) ≤ radius B * (1 + 1000*errB x B)
  disjoint : ∀ A ∈ s, ∀ B ∈ s, A ≠ B → apart (row x A) (row x B)

def Interaction (μ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {s : Finset (Block b)},
    2 ≤ n → StrictMono x → Nearest x b → Selected x b u s → Layout x b s ∧
    (∑ B ∈ s, weightB u B * chargeB x s B) ≤ C * defect x b u μ

namespace Row
variable (A : Row k)

def expn (a : ℝ) (i : Fin k) (z : ℝ) : ℝ :=
  Stopping.exponent (Regular.ray (mass (Mixture.vector k a)) 0 i)
    (Regular.ray (mass (Mixture.vector k a)) 0 i.rev) 1 1 (A.x i) A.h z

def passes (a t z : ℝ) : ℝ :=
  ∑ i, if |z-A.x i| < |z-t| then A.expn a i z else 0

def own (a : ℝ) (i : Fin k) (z : ℝ) : ℝ :=
  Stopping.F (A.expn a i z) + A.passes a (A.x i) z

def inside (p : ℝ) := 1/(p-A.left) + 1/(A.right-p)
def outside (p : ℝ) := 1/(A.left-p) - 1/(A.right-p)
def twist (p : ℝ) := Real.log ((p-A.left)/(A.right-p))
def rotate (p q : ℝ) := A.twist p - A.twist q

end Row

def price (p : ℝ) (f : ℝ → ℝ) : ℝ := ∫ z, f z / (z-p)^2
def Paid (p : ℝ) (f : ℝ → ℝ) : Prop := Integrable (fun z => f z / (z-p)^2)

end WeightedHilbert.Bearing
