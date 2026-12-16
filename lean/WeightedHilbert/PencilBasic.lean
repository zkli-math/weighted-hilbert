import WeightedHilbert.Basic

/-!
# The six finite comparisons in Section 4

All decimal constants in the statement are exact rationals.
-/
noncomputable section
namespace WeightedHilbert.Pencil

def L : ℝ := 31581133491378037656915644462779165875058 / 10^40

def c : ℝ := 9644941894941220982833938745136211430401 / 10^40

def ε : ℝ := 1 / 10^40

/-- Strict upper bound on every nonzero vector. -/
def Strict (n : ℕ) (t z : ℝ) : Prop :=
  ∀ u : Fin n → ℂ, u ≠ 0 → model n t u < z * ∑ i, mass u i

/-- A vector witnesses the strict reverse inequality. -/
def Exceeds (n : ℕ) (t z : ℝ) : Prop :=
  ∃ u : Fin n → ℂ, z * ∑ i, mass u i < model n t u

def Six : Prop :=
  Strict 42 (964/1000) (31581133/10^7) ∧
  Strict 43 (965/1000) (31581133/10^7) ∧
  Exceeds 42 c L ∧ Exceeds 43 c L ∧
  Strict 42 c (L+ε) ∧ Strict 43 c (L+ε)

end WeightedHilbert.Pencil
