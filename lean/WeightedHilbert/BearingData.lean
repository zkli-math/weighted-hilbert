import WeightedHilbert.Bearing
import WeightedHilbert.ProfileStability
import WeightedHilbert.RegularProfiles

/-!
# Blocks in the phase estimate

The comparison only needs a fixed small upper bound on the total
distortion. The proof in Lean uses 10⁻⁶. A block whose weight has
been set to zero still contributes all of its sites to the definition
of the spacings.
-/
noncomputable section
open MeasureTheory ComplexConjugate Finset
namespace WeightedHilbert.Bearing
open Profile

variable {n : ℕ} {b : Fin n → ℝ}

def weightB (u : Fin n → ℂ) (B : Block b) : ℝ := ∑ i, B.weights u i
def errB (x : Fin n → ℝ) (B : Block b) : ℝ := ∑ i, B.distortion x i
def defect (x b : Fin n → ℝ) (u : Fin n → ℂ) (μ : ℝ) := μ * W b u - H x u
def shift {k : ℕ} (a : ℝ) (i : Fin k) : ℝ :=
  -a * Real.log (((i.val : ℝ)+1) / ((k:ℝ)-i.val))
def target {k : ℕ} (a : ℝ) (i : Fin k) : ℂ := Mixture.vector k a i * cis (shift a i)
def modelUnit {k : ℕ} (a : ℝ) (i : Fin k) : ℂ := unit (Mixture.vector k a i) * cis (shift a i)

structure Selected (x b : Fin n → ℝ) (u : Fin n → ℂ) (s : Finset (Block b)) : Prop where
  distortion : ∀ B ∈ s, errB x B ≤ 1/10^6
  positive : ∀ B ∈ s, 0 < weightB u B
  lower : ∀ B ∈ s, ∀ i, weightB u B ≤ 1000 * B.weights u i
  support : ∀ j, u j ≠ 0 → ∃ B ∈ s, ∃ i, B.site i = j

def Adjacent (a : ℝ) (u : Fin n → ℂ) (B : Block b) (T : ℝ) : Prop :=
  ∀ i j : Fin B.len, i.val + 1 = j.val →
    ‖unit (u (B.site i)) * conj (unit (u (B.site j))) -
        modelUnit a i * conj (modelUnit a j)‖^2 ≤ T

def Reduced (a μ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {s : Finset (Block b)},
    2 ≤ n → StrictMono x → Nearest x b → Selected x b u s → IsPhaseMax x 0 u →
    ∃ T : Block b → ℝ, (∀ B ∈ s, 0 ≤ T B ∧ Adjacent a u B (T B)) ∧
      (∑ B ∈ s, weightB u B * T B) ≤ C * defect x b u μ

def blockError (u : Fin n → ℂ) (a : ℝ) (B : Block b) (γ : ℂ) : ℝ :=
  ∑ i : Fin B.len, ‖u (B.site i) / (↑(Real.sqrt (b (B.site i))) : ℂ) -
    γ * (↑(rms (B.weights u) (B.model a)) : ℂ) * target a i‖^2

def PhaseEstimate (a μ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {x b : Fin n → ℝ}, 2 ≤ n → StrictMono x →
    Nearest x b → ∀ u : Fin n → ℂ, ∃ γ : Block b → ℂ, (∀ B, ‖γ B‖ = 1) ∧
     (∑ B : Block b, blockError u a B (γ B)) ≤ C * defect x b u μ

end WeightedHilbert.Bearing
