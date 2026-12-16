import WeightedHilbert.Stopping

/-!
# The regular rays on a unit progression

Definitions for Section 8. The grid is numbered from 1 and the index
type is numbered from 0. The expression for P is the finite expansion of
the backward recursion, including its terminal term.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators
namespace WeightedHilbert.Regular

open Stopping
variable {n : ℕ}

/-- The base exponent when approaching the real point from the right ray at i. -/
def K (m : Fin n → ℝ) (i : Fin n) (v : ℝ) : ℝ :=
  Real.log (1 + (m i / v ^ 2) /
    (1 + ∑ j, if grid n j < grid n i ∨ grid n i + 2 * v < grid n j then
      pole (grid n) m j (grid n i + v) else 0))

/-- The two closed intervals where the exponent is reduced. -/
def band : Set ℝ := Icc (3 / 8) (1 / 2) ∪ Icc (25 / 32) 16

/-- At the terminal site there is no correction. -/
def R (m : Fin n → ℝ) (i : Fin n) : ℝ → ℝ :=
  if i.val + 1 = n then 0 else band.indicator (fun v => 5 / 2 * K m i v)

def allowance (i : Fin n) : ℝ :=
  if i.val + 1 = n then 0 else 3 / 4

/-- The two integrals defining J at unit ratios. -/
def J₀ (m : Fin n → ℝ) (i : Fin n) (y : ℝ) : ℝ :=
  (∫ v in Ioi (0 : ℝ), K m i v / (1 + y*v)^2) +
  ∫ v in Ioo (0 : ℝ) (1/(2*y)), K m i.rev v / (1 - y*v)^2

/-- The price of the sites strictly to the right of i. -/
def P (m : Fin n → ℝ) (D : ℝ) (i : Fin n) (y : ℝ) : ℝ :=
  D / (1 + ((n : ℝ) - 1 - i.val) * y) +
  ∑ j, if i < j then
    let h := 1 + (grid n j - grid n i - 1) * y
    y / h ^ 2 * J₀ m j (y / h)
  else 0

/-- One rightward ray. The opposite ray on the same site has index i.rev. -/
def ray (m : Fin n → ℝ) (D : ℝ) (i : Fin n) : Ray where
  K := K m i
  R := R m i
  P := P m D i
  T := (∫ v in Ioi (0 : ℝ), F (K m i v) / v^2) + P m D i 1
  ξ := allowance i

@[simp] lemma k_one (m : Fin n → ℝ) (D : ℝ) (i : Fin n) (v : ℝ) :
    k (ray m D i) 1 v = K m i v := by simp [k, ray, ell]

lemma J_one (m : Fin n → ℝ) (D : ℝ) (i : Fin n) (y : ℝ) :
    J (ray m D i) (ray m D i.rev) y 1 = J₀ m i y := by
  simp only [J, k_one, J₀]
  rfl

lemma ray_T (m : Fin n → ℝ) (D : ℝ) (i : Fin n) :
    (ray m D i).T = A (ray m D i) 1 + P m D i 1 := by
  simp only [A, k_one]
  rfl

@[simp] lemma P_zero (m : Fin n → ℝ) (D : ℝ) (i : Fin n) : P m D i 0 = D := by
  simp [P]

lemma P_last (m : Fin n → ℝ) (D : ℝ) {i : Fin n} (hi : i.val + 1 = n) (y : ℝ) :
    P m D i y = D := by
  have hn : (i.val : ℝ) + 1 = n := by exact_mod_cast hi
  have hj (j : Fin n) : ¬ i < j := by
    intro h
    have h' : i.val < j.val := h
    omega
  have he : (n : ℝ) - 1 - i.val = 0 := by linarith
  simp [P, he, hj]

end WeightedHilbert.Regular
