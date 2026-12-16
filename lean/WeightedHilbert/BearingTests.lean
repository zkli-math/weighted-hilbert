import WeightedHilbert.BearingRow

/-!
# Local estimates in the phase law

The scalar cost at an exterior site and its mixed version are compared
with the cost of uniform measure on the occupied interval. A row whose
nearest site is too close will be omitted in the comparison.
-/
noncomputable section
open MeasureTheory ComplexConjugate Finset
namespace WeightedHilbert.Bearing
open Profile
open scoped Classical

def away {k : ℕ} (A : Row k) (p q d : ℝ) : Prop :=
  q + d ≤ A.left + A.h ∨ A.right - A.h + d ≤ p

def D (a : ℝ) := 2*Real.pi*a
def expense {k : ℕ} (A : Row k) (d : ℝ) := A.err*A.h/d^2 + A.h^3/d^4

structure ScalarPrices (a μ C : ℝ) : Prop where
  one : 1 ≤ C
  own : ∀ {k : ℕ} {A : Row k}, Sound A → ∀ i, Paid (A.x i) (A.own a i) ∧
    |price (A.x i) (A.own a i) -
       (2*Real.pi*μ/A.h - D a * A.inside (A.x i))| ≤ C * A.err/A.h
  other : ∀ {k : ℕ} {A : Row k} {t d : ℝ}, Sound A → A.h ≤ d → away A t t d →
    Paid t (A.passes a t) ∧ price t (A.passes a t) ≤ C*A.h/d^2 ∧
    (2*A.h ≤ d → |price t (A.passes a t) - D a * A.outside t| ≤ C * expense A d)

def reference {k : ℕ} (a : ℝ) (i j : Fin k) : ℝ :=
  angle (grid k i) (grid k j) (logPart (grid k) (Mixture.vector k a) 1 i)
      (logPart (grid k) (Mixture.vector k a) 1 j)

structure MixedPrices (a C : ℝ) : Prop where
  one : 1 ≤ C
  own : ∀ {k : ℕ} {A : Row k}, Sound A → ∀ i j : Fin k, i.val+1 = j.val →
    Integrable (weighted (A.x i) (A.x j) (A.own a i) (A.own a j)) ∧
    |angle (A.x i) (A.x j) (A.own a i) (A.own a j) - reference a i j| ≤ C * A.err
  other : ∀ {k : ℕ} {A : Row k} {p q d : ℝ}, Sound A → p < q → A.h ≤ d → away A p q d →
    Integrable (weighted p q (A.passes a p) (A.passes a q)) ∧
    |angle p q (A.passes a p) (A.passes a q) -
       (if 2*A.h ≤ d then D a * A.rotate p q else 0)| ≤
         C * ((q-p) * expense A d + (q-p)^2 * A.h^2 / d^4)

def bill {n : ℕ} {b : Fin n → ℝ} (x : Fin n → ℝ) (s : Finset (Block b))
    (B : Block b) (a : ℝ) (i : Fin B.len) (z : ℝ) :=
  (row x B).own a i z + ∑ A ∈ s.erase B, (row x A).passes a (x (B.site i)) z

end WeightedHilbert.Bearing
