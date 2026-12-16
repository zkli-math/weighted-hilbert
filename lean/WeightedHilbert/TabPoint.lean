import WeightedHilbert.TabLineProfile
import Arithmetic.TabPolynomialData
import WeightedHilbert.StringsEntry

/-!
# Pointwise forms for the polynomial verification

The two end charges are affine in the second argument of `target`. The
coefficient of each charge is nonnegative precisely on the indicated
cone. At an end where both exponents agree we can always take `z=y`.
-/
noncomputable section
open Set
namespace WeightedHilbert.Tab
open Strings Stopping

/-- The five possible pointwise conclusions of a polynomial comparison.
The two constants d and e occur only in the last case. -/
def Point (P : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (d e : ℝ) (m : PolyMode) (y : ℝ) : Prop :=
  match m with
  | .front g => U y y ≤ P (w g y) / (1-(1-(g:ℝ))*y)
  | .cap => 2*(1-y)*U y y ≤ P (1/2)
  | .edge g mix => U y (if mix then y/g else y) ≤ P (y/g)
  | .knot x mix => U y (if mix then (x:ℝ) else y) ≤ P x
  | .plain mix => U y (if mix then 1 else y) ≤ d+y*e

theorem ell_rho_pos : 0 < ell ρ := by norm_num [ell,ρ]

theorem Row.target_le_upper {t tb : Row} {C₁ Cρ : ℝ → ℝ} {y z : ℝ}
    (hlo : y ≤ z) (hhi : ρ*z ≤ y)
    (h₁ : passing t.K tb.K y ≤ C₁ y) (hρ : passing t.K tb.L y ≤ Cρ y) :
    t.target tb y z ≤ upper t.ray.P C₁ Cρ y z := by
  have hm : 0 ≤ (z-y)/ell ρ := div_nonneg (sub_nonneg.mpr hlo) ell_rho_pos.le
  have hn : (z-y)/ell ρ ≤ y := by
    rw [div_le_iff₀ ell_rho_pos]
    norm_num [ell,ρ] at hhi ⊢
    linarith only [hhi]
  unfold Row.target upper
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hn),
    mul_le_mul_of_nonneg_left hρ hm]

theorem Row.target_flat {t tb : Row} (he : tb.K = tb.L) (y z : ℝ) :
    t.target tb y z = t.target tb y y := by
  simp [Row.target,upper,he]

theorem liftP_left (P : ℝ → ℝ) {y : ℝ} (hy : 0 ≤ y) (hle : y ≤ 1/999) :
    liftP true P (y/(1+y))/(1+y) = D₀ := by
  have hp : 0 < 1 + y := by positivity
  have hmem : y/(1+y) ∈ Icc (0:ℝ) (1/1000) :=
    ⟨div_nonneg hy hp.le,(div_le_iff₀ hp).mpr (by linarith only [hle])⟩
  rw [liftP,if_pos ⟨rfl,hmem⟩,div_div]
  have ht : (1-y/(1+y))*(1+y) = 1 := by
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hp.ne']
    ring
  rw [ht,div_one]

theorem liftP_right {b : Bool} (P : ℝ → ℝ) {y : ℝ}
    (h : b = true → 1/999 < y) :
    liftP b P (y/(1+y)) = P (y/(1+y)) := by
  rw [liftP,if_neg]
  rintro ⟨hb,hm⟩
  have hy := h hb
  have hp : 0 < 1 + y := by linarith only [hy]
  linarith only [hy,(div_le_iff₀ hp).mp hm.2]

end WeightedHilbert.Tab
