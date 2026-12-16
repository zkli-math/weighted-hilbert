import WeightedHilbert.BearingBandOutBlocks
import WeightedHilbert.RateImage

/-!
# First K diagonals on a logarithmic scale

The constants in the next statements need not agree. We use a finite
set of permitted sites and retain the original list for every index.
Thus zeros never affect the width or the nearest spacings.
-/
noncomputable section
open Finset
open scoped Classical
namespace WeightedHilbert.Bearing.Band.Local
open Profile Strings

variable {n : ℕ}

def OnList (u : Fin n → ℂ) (s : Finset (Fin n)) : Prop :=
  ∀ i, u i ≠ 0 → i ∈ s

def Single (b : Fin n → ℝ) (s : Finset (Fin n)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Out.Same b i j

def pay (b P : Fin n → ℝ) (u : Fin n → ℂ) : ℝ := ∑ i, Profile.sizeOf b u i * P i

def Prices : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {x b : Fin n → ℝ}, StrictMono x → Admissible x b →
    ∀ (s : Finset (Fin n)) (c : Fin n → ℝ), (∀ i, 0 < c i) →
    ∀ (u : Fin n → ℂ), OnList u s →
      |H x u| ≤ C * pay b
        (fun i => 1 / c i + ∑ j ∈ s, c j * Rate.kernel x b j i) u

def Windows : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {n K : ℕ} {x b : Fin n → ℝ}, 1 ≤ K → StrictMono x → Admissible x b →
    ∀ (s : Finset (Fin n)) (P : Fin n → ℝ), (∀ i, 0 ≤ P i) →
      (∀ t : Finset (Fin n), t ⊆ s → t.card ≤ 2*K →
        ∀ u : Fin n → ℂ, OnList u t → |H x u| ≤ pay b P u) →
      ∀ u : Fin n → ℂ, OnList u s → |partialSum x u K| ≤ C * pay b P u

def Select : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {n K : ℕ} {x b : Fin n → ℝ}, 1 ≤ K → StrictMono x → Admissible x b →
    ∀ (P : Fin n → ℝ), (∀ i, 0 ≤ P i) →
      (∀ s : Finset (Fin n), Single b s →
        ∀ u : Fin n → ℂ, OnList u s → |partialSum x u K| ≤ pay b P u) →
      ∀ u : Fin n → ℂ, |partialSum x u K - grouped x b u K| ≤ C * pay b P u

structure Scales (x b r : Fin n → ℝ) (R : ℝ) : Prop where
  bounds : ∀ i, 1 ≤ r i ∧ r i ≤ R
  plain : ∀ i, ¬ ActiveBlock b i → r i = 1
  separated : ∀ i j, ActiveBlock b i → ActiveBlock b j → ¬ Out.Same b i j →
    r i * r j * (b i * b j) ≤ |x i - x j|^2

def Choose (μ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {x b : Fin n → ℝ}, 2 ≤ n → StrictMono x → Nearest x b →
    ∀ (u : Fin n → ℂ) (R : ℝ), 1 ≤ R → ∃ r, Scales x b r R ∧
      pay b (fun i => 1 / (r i)^4) u ≤ C * (defect x b u μ + W b u / R^4)

def Logs : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {n K : ℕ} {x b r : Fin n → ℝ} {R : ℝ},
    1 ≤ K → StrictMono x → Admissible x b → Scales x b r R →
    ∀ s : Finset (Fin n), Single b s → s.card ≤ 2*K →
      ∀ i ∈ s, (∑ j ∈ s, r j * Rate.kernel x b j i) ≤
        C * (if ActiveBlock b i then Real.log (2*(K:ℝ)) else R)

end WeightedHilbert.Bearing.Band.Local
