import WeightedHilbert.Phase
import WeightedHilbert.RegularProfiles

/-!
# Identities at a solution of the unit system

Section 8.1. The inputs are the finite linear equations and quadratic
inequality. Positive definiteness can be weakened to semidefiniteness here.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators
namespace WeightedHilbert.Regular

open Stopping
variable {n : ℕ}

lemma grid_order (n : ℕ) : StrictMono (grid n) := by
  intro i j hij
  simp only [grid, add_lt_add_iff_right, Nat.cast_lt]
  exact hij

/-- On a fixed product of circles, the linear system eliminates the mixed term. -/
theorem phase_max_of_solution {a μ : ℝ} {v : Fin n → ℂ}
    (hQ : ∀ u : Fin n → ℂ, H (grid n) u ≤ ∑ i, (μ - a * endWeight n i) * mass u i)
    (hsol : ∀ i, cauchy (grid n) v 1 (grid n i) =
      ((μ - a * endWeight n i : ℝ) : ℂ) * v i) : IsPhaseMax (grid n) 1 v := by
  intro u hu
  let w := u - v
  have hw : v + w = u := by simp [w]
  have hm (i : Fin n) : mass (v + w) i = mass v i := by rw [hw, hu]
  have hs (i : Fin n) :
      2 * (conj (w i) * cauchy (grid n) v 1 (grid n i)).re =
        -((μ - a * endWeight n i) * mass w i) := by
    have he := hm i
    unfold mass at he
    rw [Pi.add_apply, Complex.normSq_add, mul_comm (v i)] at he
    rw [hsol, mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    unfold mass
    have hd : 2 * (conj (w i) * v i).re = -Complex.normSq (w i) := by linarith
    rw [← mul_assoc, mul_comm 2, mul_assoc, hd, mul_neg]
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hs i)
  rw [← Finset.mul_sum, Finset.sum_neg_distrib] at hh
  rw [← hw, Phase.phase_add, Complex.re_sum, hh]
  linarith [hQ w]

/-- Formula (8.3), with integrability. -/
theorem site_integral {a μ : ℝ} {v : Fin n → ℂ}
    (hmax : IsPhaseMax (grid n) 1 v)
    (hsol : ∀ i, cauchy (grid n) v 1 (grid n i) =
      ((μ - a * endWeight n i : ℝ) : ℂ) * v i)
    (hm : ∀ i, 0 < mass v i) (i : Fin n) :
    Integrable (siteLog (grid n) v 1 i) ∧
    (∫ y, siteLog (grid n) v 1 i y) =
      2 * Real.pi * μ - (2 * Real.pi * a) * endWeight n i := by
  have hn : v i ≠ 0 := Complex.normSq_pos.mp (hm i)
  obtain ⟨hint, hv⟩ := siteLaw _ (grid_order n).injective _ _ zero_le_one hmax i hn
  refine ⟨hint, ?_⟩
  rw [hv, hsol, mul_div_cancel_right₀ _ hn, Complex.ofReal_re]
  ring

/-- Formula (8.4), first the exact integral and then its upper estimate. -/
theorem reserve_integral {v : Fin n → ℂ} (hmax : IsPhaseMax (grid n) 1 v) :
    Integrable (fun y => Real.log (1 + density (grid n) (mass v) y)) ∧
    (∫ y, Real.log (1 + density (grid n) (mass v) y)) =
      2 * Real.pi * (∑ i, v i).re := by
  simpa only [one_pow, div_one] using
    (backgroundLaw _ (grid_order n).injective _ _ zero_lt_one hmax)

theorem reserve_bound {v : Fin n → ℂ} {a : ℝ} (hmax : IsPhaseMax (grid n) 1 v)
    (hE : (∑ i, v i).re ≤ a * ((n : ℝ) + 1)) :
    (∫ y, Real.log (1 + density (grid n) (mass v) y)) ≤
      ((n : ℝ) + 1) * (2 * Real.pi * a) := by
  rw [(reserve_integral hmax).2]
  exact (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 2 * Real.pi)).trans_eq
    (by ring)

end WeightedHilbert.Regular
