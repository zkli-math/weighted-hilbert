import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weighted Hilbert problem

The index type is arbitrary and finite. Both orders of each pair occur.
Division by zero in Lean gives zero, so our full double sum omits the diagonal.
The auxiliary radii are allowed to be smaller than the nearest spacings.
-/
noncomputable section
open MeasureTheory ComplexConjugate
open scoped BigOperators
namespace WeightedHilbert

variable {ι : Type} [Fintype ι]

/-- Separation with auxiliary radii, including the singleton convention. -/
structure Admissible (x b : ι → ℝ) : Prop where
  pos : ∀ i, 0 < b i
  sep : ∀ i j, i ≠ j → b i ≤ |x i - x j|

/-- All the points enter the computation of the spacings. -/
structure Nearest (x b : ι → ℝ) : Prop extends Admissible x b where
  attains : ∀ i, ∃ j, i ≠ j ∧ |x i - x j| = b i

def mass (u : ι → ℂ) : ι → ℝ := fun i => Complex.normSq (u i)

/-- The scalar inside the absolute value, including the factor i. -/
def cForm (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, Complex.I * conj (u i) * u j / ((x i - x j : ℝ) : ℂ)

def H (x : ι → ℝ) (u : ι → ℂ) : ℝ := (cForm x u).re

def weight (b m : ι → ℝ) : ℝ := ∑ i, m i / b i

def W (b : ι → ℝ) (u : ι → ℂ) : ℝ := weight b (mass u)

def phase (x : ι → ℝ) (r : ℝ) (u : ι → ℂ) : ℝ :=
  H x u + 2 * r * (∑ i, u i).re

def IsPhaseMax (x : ι → ℝ) (r : ℝ) (u : ι → ℂ) : Prop :=
  ∀ v : ι → ℂ, mass v = mass u → phase x r v ≤ phase x r u

def pole (x m : ι → ℝ) (i : ι) (y : ℝ) : ℝ := m i / (y - x i) ^ 2

def density (x m : ι → ℝ) (y : ℝ) : ℝ := ∑ i, pole x m i y

def phi (s : ℝ) : ℝ := s * Real.log s

def entropy (x m : ι → ℝ) (s y : ℝ) : ℝ :=
  phi (s + density x m y) - phi s - ∑ i, phi (pole x m i y)

def energy (x m : ι → ℝ) (s : ℝ) : ℝ :=
  (∫ y : ℝ, entropy x m s y) / (2 * Real.pi)

def occupied (x b : ι → ℝ) : Set ℝ := {y | ∃ i, |y - x i| < b i}

def spanLength (x b : ι → ℝ) : ℝ := volume.real (occupied x b)

def exterior (x b m : ι → ℝ) : ℝ := ∫ y in (occupied x b)ᶜ, density x m y

/-- The phase identity, including the needed integrability assertion. -/
def PhaseIdentity : Prop :=
  ∀ {I : Type} [Fintype I] (x : I → ℝ), Function.Injective x →
    ∀ (u : I → ℂ) (r : ℝ), 0 ≤ r →
      Integrable (entropy x (mass u) (r ^ 2)) ∧
      (IsPhaseMax x r u → energy x (mass u) (r ^ 2) = phase x r u)

/-- Unit progression numbered from 1 in the paper. -/
def grid (n : ℕ) (i : Fin n) : ℝ := (i.val : ℝ) + 1

def endWeight (n : ℕ) (i : Fin n) : ℝ :=
  1 / ((i.val : ℝ) + 1) + 1 / ((n : ℝ) - i.val)

def diag (n : ℕ) (u : Fin n → ℂ) : ℝ :=
  ∑ i, endWeight n i * mass u i

def model (n : ℕ) (a : ℝ) (u : Fin n → ℂ) : ℝ :=
  H (grid n) u + a * diag n u + Complex.normSq (∑ i, u i) / (a * ((n : ℝ) + 1))

def ModelBound (n : ℕ) (a c : ℝ) : Prop :=
  ∀ u, model n a u ≤ c * ∑ i, mass u i

def TwoBound (a c : ℝ) : Prop := ModelBound 42 a c ∧ ModelBound 43 a c

/-- A finite universal constant for the problem as asked. -/
def Works (c : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (x b : I → ℝ), Nearest x b →
    ∀ u : I → ℂ, |H x u| ≤ c * W b u

def WorksAux (c : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (x b : I → ℝ), Admissible x b →
    ∀ u : I → ℂ, |H x u| ≤ c * W b u

def Strong (a c : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (x b : I → ℝ), Admissible x b →
    ∀ u : I → ℂ, |H x u| + a * exterior x b (mass u) +
      Complex.normSq (∑ i, u i) / (a * spanLength x b) ≤ c * W b u

end WeightedHilbert

