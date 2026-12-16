import WeightedHilbert.BearingProof

/-!
# The part of the form close to the diagonal

Both orders of a pair are recorded by twice the imaginary part with
indices in increasing order. The width K counts positions in the list.
It does not use the physical distances between points.
-/
noncomputable section
open Finset ComplexConjugate
open scoped Classical
namespace WeightedHilbert.Bearing.Band
open Profile

variable {n : ℕ} {b : Fin n → ℝ}

def term (x : Fin n → ℝ) (u : Fin n → ℂ) (K : ℕ) (i j : Fin n) :=
  if i < j ∧ j.val ≤ i.val + K then
    2 * (conj (u i) * u j).im / (x j - x i)
  else 0

def partialSum (x : Fin n → ℝ) (u : Fin n → ℂ) (K : ℕ) :=
  ∑ i, ∑ j, term x u K i j

def within (x : Fin n → ℝ) (u : Fin n → ℂ) (K : ℕ) (B : Block b) :=
  ∑ i, ∑ j, term x u K (B.site i) (B.site j)

def grouped (x b : Fin n → ℝ) (u : Fin n → ℂ) (K : ℕ) :=
  ∑ B : Block b, within x u K B

def value (k : ℕ) (a : ℝ) (K : ℕ) :=
  partialSum (grid k) (target a) K / Mixture.total k a

def model (b : Fin n → ℝ) (u : Fin n → ℂ) (a : ℝ) (K : ℕ) :=
  ∑ B : Block b, weightB u B * value B.len a K

def Inner (a μ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {x b : Fin n → ℝ}, 2 ≤ n → StrictMono x → Nearest x b →
    ∀ (u : Fin n → ℂ) (K : ℕ) (t : ℝ), 0 < t → t ≤ 1 →
      |grouped x b u K - model b u a K| ≤
        C * (t * W b u + defect x b u μ / t)

def Outer (μ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {x b : Fin n → ℝ}, 2 ≤ n → StrictMono x → Nearest x b →
    ∀ (u : Fin n → ℂ) (K : ℕ) (t : ℝ), 1 ≤ K → 0 < t → t ≤ 1 →
      |partialSum x u K - grouped x b u K| ≤
        C * ((K:ℝ)*t*W b u + defect x b u μ / t^3)

def NearPairs (a μ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {x b : Fin n → ℝ}, 2 ≤ n → StrictMono x → Nearest x b →
    ∀ (u : Fin n → ℂ) (K : ℕ) (t : ℝ), 1 ≤ K → 0 < t → t ≤ 1 →
      |partialSum x u K - (blockWeight 42 b u * value 42 a K +
        blockWeight 43 b u * value 43 a K)| ≤
        C * ((K:ℝ)*t*W b u + defect x b u μ / t^3)

end WeightedHilbert.Bearing.Band
