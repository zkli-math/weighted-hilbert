import WeightedHilbert.Phase

/-!
# A signed integral for the relative phases

This interface is used by the companion note. The factor at the nearer
pole makes the integral absolutely convergent on the real line.
-/
noncomputable section
open MeasureTheory ComplexConjugate
namespace WeightedHilbert.Bearing

def unit (z : ℂ) := z / (‖z‖ : ℂ)

def cis (t : ℝ) := Complex.exp (↑t * Complex.I)

def kernel (p q z : ℝ) := 1/(z-q) - 1/(z-p)

def near (p q : ℝ) (f g : ℝ → ℝ) (z : ℝ) :=
  if z < (p+q)/2 then f z else g z

def weighted (p q : ℝ) (f g : ℝ → ℝ) (z : ℝ) :=
  kernel p q z * near p q f g z

def angle (p q : ℝ) (f g : ℝ → ℝ) := ∫ z, weighted p q f g z

def logPart {ι : Type} [Fintype ι] (x : ι → ℝ) (u : ι → ℂ) (r : ℝ) (i : ι) (z : ℝ) :=
  Real.log ((r^2 + density x (mass u) z) / pole x (mass u) i z)

def ArgumentLaw : Prop :=
  ∀ {ι : Type} [Fintype ι] {x : ι → ℝ} {u : ι → ℂ} {r : ℝ},
    Function.Injective x → 0 ≤ r → IsPhaseMax x r u → ∀ {i j}, x i < x j →
    u i ≠ 0 → u j ≠ 0 →
    Integrable (weighted (x i) (x j) (logPart x u r i) (logPart x u r j)) ∧
    cis (angle (x i) (x j) (logPart x u r i) (logPart x u r j) / (2 * Real.pi)) =
      Complex.I * unit (u i) * conj (unit (u j))

end WeightedHilbert.Bearing
