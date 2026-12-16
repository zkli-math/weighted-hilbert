import WeightedHilbert.ExteriorProgression

/-!
# Reflection at the center of the progression

A coordinate of the solution and the conjugate coordinate at the
reflected site are paired. The powers of t needed in the exterior
comparison can then be removed exactly.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate
open scoped Classical
namespace WeightedHilbert.Exterior

variable {n : ℕ}

def center (n : ℕ) := ((n:ℝ)+1)/2
def shift (i : Fin n) := grid n i - center n
def q (i : Fin n) (s : ℝ) := (1-shift i^2*s)⁻¹
def A (v : Fin n → ℂ) (s : ℝ) := ∑ i, (v i).re * q i s
def B (v : Fin n → ℂ) (s : ℝ) := ∑ i, shift i * (v i).im * q i s
def J (v : Fin n → ℂ) (s : ℝ) :=
  ∑ i, shift i^2 * (v i).re * (3-shift i^2*s) * (q i s)^2
def U (v : Fin n → ℂ) (s : ℝ) :=
  ∑ i, shift i * (v i).im * (q i s)^2
def E (v : Fin n → ℂ) := (∑ i, v i).re
def M (v : Fin n → ℂ) := ∑ i, mass v i
def numerator (v : Fin n → ℂ) (s : ℝ) :=
  J v s - (E v + s * J v s) * B v s + 2*U v s*A v s

lemma shift_rev (i : Fin n) : shift i.rev = -shift i := by
  rw [shift, Regular.grid_rev, shift, center]
  ring

lemma shift_le (i : Fin n) : |shift i| ≤ center n := by
  have h : (i.val:ℝ) < n := by exact_mod_cast i.isLt
  unfold shift center grid
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]

lemma average (f : Fin n → ℝ) : ∑ i, f i = ∑ i, (f i + f i.rev)/2 := by
  have he : ∑ i : Fin n, f i.rev = ∑ i, f i := Fintype.sum_equiv Fin.revPerm _ _ fun i => rfl
  rw [← Finset.sum_div, Finset.sum_add_distrib, he]
  ring

variable {x t : ℝ} {v : Fin n → ℂ}

structure Seen (n : ℕ) (x t : ℝ) : Prop where
  before : ∀ i, x < grid n i
  positive : 0 < t
  change : center n - x = 1/t

namespace Seen

lemma along (h : Seen n x t) (i : Fin n) :
    0 < 1+shift i*t := by
  have hp := h.positive
  have he : (grid n i-x)*t = 1+shift i*t := by
    unfold shift
    have h₀ := (eq_div_iff hp.ne').mp h.change
    linarith
  rw [← he]
  exact mul_pos (sub_pos.mpr (h.before i)) hp

lemma opposite (h : Seen n x t) (i : Fin n) : 0 < 1-shift i*t := by
  simpa [shift_rev, sub_eq_add_neg] using h.along i.rev

lemma d (h : Seen n x t) (i : Fin n) :
    x - grid n i = -(1+shift i*t)/t := by
  have hp := h.positive
  apply (eq_div_iff hp.ne').mpr
  have h₀ := (eq_div_iff hp.ne').mp h.change
  unfold shift
  linarith

lemma d_rev (h : Seen n x t) (i : Fin n) :
    x - grid n i.rev = -(1-shift i*t)/t := by
  simpa [shift_rev, sub_eq_add_neg] using h.d i.rev

lemma q_eq (h : Seen n x t) (i : Fin n) :
    q i (t^2) = 1/((1+shift i*t)*(1-shift i*t)) := by
  have _ := h.positive
  rw [q, one_div, show (1+shift i*t)*(1-shift i*t) = 1-shift i^2*t^2 by ring]

lemma avg₁ (h : Seen n x t) (i : Fin n) (b : ℝ) :
    (b/(x-grid n i) + b/(x-grid n i.rev))/2 = -t * (b * q i (t^2)) := by
  have hp := h.positive
  have h₁ := h.along i
  have h₂ := h.opposite i
  rw [h.d i, h.d_rev i, h.q_eq i]
  field_simp
  ring

lemma diff₁ (h : Seen n x t) (i : Fin n) (b : ℝ) :
    (b/(x-grid n i) + (-b)/(x-grid n i.rev))/2 = t^2 * (shift i * b * q i (t^2)) := by
  have hp := h.positive
  have h₁ := h.along i
  have h₂ := h.opposite i
  rw [h.d i, h.d_rev i, h.q_eq i]
  field_simp
  ring

lemma avg₂ (h : Seen n x t) (i : Fin n) (b : ℝ) :
    (b/(x-grid n i)^2 + b/(x-grid n i.rev)^2)/2 =
      t^2 * (b + t^2 * (shift i^2 * b * (3-shift i^2*t^2) * q i (t^2)^2)) := by
  have hp := h.positive
  have h₁ := h.along i
  have h₂ := h.opposite i
  rw [h.d i, h.d_rev i, h.q_eq i]
  field_simp
  ring

lemma diff₂ (h : Seen n x t) (i : Fin n) (b : ℝ) :
    (b/(x-grid n i)^2 + (-b)/(x-grid n i.rev)^2)/2 =
      -2*t^3 * (shift i * b * q i (t^2)^2) := by
  have hp := h.positive
  have h₁ := h.along i
  have h₂ := h.opposite i
  rw [h.d i, h.d_rev i, h.q_eq i]
  field_simp
  ring

end Seen

end WeightedHilbert.Exterior

