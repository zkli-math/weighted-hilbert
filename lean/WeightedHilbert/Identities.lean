import WeightedHilbert.Basic
/-!
# Analytic intermediate statements

The statements in this file serve as interfaces between files.
A definition of a proposition carries no assertion that it holds.
-/
noncomputable section
open MeasureTheory ComplexConjugate
namespace WeightedHilbert
variable {ι : Type} [Fintype ι]

def cauchy (x : ι → ℝ) (u : ι → ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  (r : ℂ) + Complex.I * ∑ i, u i / (z - (x i : ℂ))

def NormalizedLog : Prop :=
  ∀ {I : Type} [Fintype I] (x : I → ℝ) (u : I → ℂ),
    Function.Injective x → (∑ i, u i).im = 0 →
    (∀ z : ℂ, 0 < z.im → cauchy x u 1 z ≠ 0) →
    Integrable (fun y : ℝ => Real.log (Complex.normSq (cauchy x u 1 y))) ∧
    (∫ y : ℝ, Real.log (Complex.normSq (cauchy x u 1 y))) =
      2 * Real.pi * (∑ i, u i).re

def PhaseMaximum : Prop :=
  ∀ {I : Type} [Fintype I] (x : I → ℝ) (m : I → ℝ), (∀ i, 0 ≤ m i) →
    ∀ r : ℝ, ∃ u : I → ℂ, mass u = m ∧ IsPhaseMax x r u

def siteLog (x : ι → ℝ) (u : ι → ℂ) (r : ℝ) (i : ι) (y : ℝ) : ℝ :=
  Real.log ((r ^ 2 + density x (mass u) y) / pole x (mass u) i y) / (y - x i)^2

def SiteLaw : Prop :=
  ∀ {I : Type} [Fintype I] (x : I → ℝ), Function.Injective x →
    ∀ (u : I → ℂ) (r : ℝ), 0 ≤ r → IsPhaseMax x r u →
    ∀ i, u i ≠ 0 →
    Integrable (siteLog x u r i) ∧
    (∫ y : ℝ, siteLog x u r i y) = 2 * Real.pi * (cauchy x u r (x i) / u i).re

def BackgroundLaw : Prop :=
  ∀ {I : Type} [Fintype I] (x : I → ℝ), Function.Injective x →
    ∀ (u : I → ℂ) (r : ℝ), 0 < r → IsPhaseMax x r u →
    Integrable (fun y => Real.log (1 + density x (mass u) y / r ^ 2)) ∧
    (∫ y : ℝ, Real.log (1 + density x (mass u) y / r ^ 2)) =
      2 * Real.pi * (∑ i, u i).re / r

def ClosedGaps (n : ℕ) (x b : Fin n → ℝ) : Prop :=
  ∀ i j, (i : Fin n).val + 1 = (j : Fin n).val → x j - x i = max (b i) (b j)

def CompressedBound (c : ℝ) : Prop :=
  ∀ (n : ℕ) (x b : Fin n → ℝ), StrictMono x → Nearest x b → ClosedGaps n x b →
     ∀ (m : Fin n → ℝ), (∀ i, 0 ≤ m i) → energy x m 0 ≤ c * weight b m

end WeightedHilbert

