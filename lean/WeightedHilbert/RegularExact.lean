import WeightedHilbert.RegularExactTelescope

/-!
# Exact regular ray costs

Section 8. The unit progression identities use no numerical comparison
for the size of the corrections. At ratio one those corrections vanish.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators
namespace WeightedHilbert.Regular

open Stopping
variable {n : ℕ}

private def base (s : Ray) : Ray where
  K := s.K
  R := 0
  P := 1
  T := 0
  ξ := 0

private lemma base_good {u : Fin n → ℂ} (hmax : IsPhaseMax (grid n) 1 u)
    (hm : ∀ i, 0 < mass u i) (D : ℝ) (i : Fin n) :
    Good (base (ray (mass u) D i)) 1 := by
  constructor
  · exact ⟨zero_lt_one, le_rfl⟩
  · intro v _
    exact le_rfl
  · intro v hv
    simpa only [k, base, ray, Pi.zero_apply, mul_zero, sub_zero] using K_pos hm i hv
  · intro v _
    exact zero_lt_one
  · exact K_int hmax hm i
  · exact aestronglyMeasurable_zero
  · simpa only [k, base, ray, Pi.zero_apply, mul_zero, sub_zero] using A_int hmax hm i
  · exact le_rfl
  · simp [base]

/-- Cost of the exact unit visiting rule, before adding the terminal reserve. -/
theorem unit_cost {u : Fin n → ℂ} (hmax : IsPhaseMax (grid n) 1 u)
    (hm : ∀ i, 0 < mass u i) (D : ℝ) (i : Fin n) :
    (∫ y, unitCharge (mass u) D i y / (y - grid n i)^2) =
      (A (ray (mass u) D i) 1 + A (ray (mass u) D i.rev) 1) +
      unitRight (mass u) D i + unitRight (mass u) D i.rev := by
  let r := ray (mass u) D
  have h := (cost_integral (x := grid n) (b := 1) (p := 1) (q := 1)
    (r := fun j => base (r j)) (l := fun j => base (r j.rev))
    (grid_order n) (fun j => zero_lt_one) (base_good hmax hm D)
    (fun j => base_good hmax hm D j.rev) i).2
  rw [← rightSum_rev (mass u) D i.rev]
  simp only [unitCharge, unitRight, siteCharge, exponent, A, rightSum, passing, forward, backward, k, base,
    r, Fin.rev_rev, Pi.one_apply, Pi.zero_apply, ell, div_one, sub_self, zero_mul, sub_zero]
    at h ⊢
  exact h

lemma unit_cost_eq_log {u : Fin n → ℂ} (hm : ∀ i, 0 < mass u i)
    (href : ∀ i, mass u i.rev = mass u i) (D : ℝ) (i : Fin n) :
    (∫ y, unitCharge (mass u) D i y / (y - grid n i)^2) = ∫ y, siteLog (grid n) u 1 i y := by
  apply integral_congr_ae
  filter_upwards [exact_visits hm href D] with y hy
  rw [siteLog, one_pow, hy.2 i]

lemma terminal_pair (D : ℝ) (i : Fin n) :
    D / ((n : ℝ) - i.val) + D / ((n : ℝ) - i.rev.val) = D * endWeight n i := by
  have h : i.val + 1 ≤ n := i.isLt
  rw [Fin.val_rev, Nat.cast_sub h, Nat.cast_add, Nat.cast_one, sub_sub_cancel]
  unfold endWeight
  ring

/-- Formula (8.7). The two terminal terms fill exactly the two endpoint weights. -/
theorem exact_budget {a μ : ℝ} {v : Fin n → ℂ}
    (hmax : IsPhaseMax (grid n) 1 v)
    (hsol : ∀ i, cauchy (grid n) v 1 (grid n i) =
      ((μ - a * endWeight n i : ℝ) : ℂ) * v i)
    (hm : ∀ i, 0 < mass v i) (href : ∀ i, mass v i.rev = mass v i) (i : Fin n) :
    (ray (mass v) (2 * Real.pi * a) i).T +
      (ray (mass v) (2 * Real.pi * a) i.rev).T = 2 * Real.pi * μ := by
  let D := 2 * Real.pi * a
  have h := unit_cost_eq_log hm href D i
  rw [unit_cost hmax hm, (site_integral hmax hsol hm i).2] at h
  change (ray (mass v) D i).T + (ray (mass v) D i.rev).T = _
  rw [ray_T, ray_T, P_one, P_one]
  have ht := terminal_pair D i
  dsimp only [D] at *
  linarith

/-- The two exact identities, conditional only on the finite unit-system inputs. -/
theorem exact_identities {a μ : ℝ} {v : Fin n → ℂ}
    (hQ : ∀ u : Fin n → ℂ, H (grid n) u ≤ ∑ i, (μ - a * endWeight n i) * mass u i)
    (hsol : ∀ i, cauchy (grid n) v 1 (grid n i) =
      ((μ - a * endWeight n i : ℝ) : ℂ) * v i)
    (hm : ∀ i, 0 < mass v i) (href : ∀ i, mass v i.rev = mass v i)
    (hE : (∑ i, v i).re ≤ a * ((n : ℝ) + 1)) :
    (∀ i, (ray (mass v) (2 * Real.pi * a) i).T +
      (ray (mass v) (2 * Real.pi * a) i.rev).T = 2 * Real.pi * μ) ∧
    (∑ i, moment (mass v) i) = 2 * Real.pi * (∑ i, v i).re ∧
    (∑ i, moment (mass v) i) ≤ ((n : ℝ) + 1) * (2 * Real.pi * a) := by
  have hmax := phase_max_of_solution hQ hsol
  refine ⟨exact_budget hmax hsol hm href, sum_moment hmax hm href, ?_⟩
  rw [sum_moment hmax hm href, ← (reserve_integral hmax).2]
  exact reserve_bound hmax hE

/-- The price of a single site seen from a point to the left of the progression. -/
lemma unit_pass {u : Fin n → ℂ} (hmax : IsPhaseMax (grid n) 1 u)
    (hm : ∀ i, 0 < mass u i) (D : ℝ) (i : Fin n) {o : ℝ} (ho : o < grid n i) :
    Integrable (passCost (ray (mass u) D i) (ray (mass u) D i.rev) 1 1 (grid n i) 1 o) ∧
    (∫ z, passCost (ray (mass u) D i) (ray (mass u) D i.rev) 1 1 (grid n i) 1 o z) =
      (1/(grid n i-o)) * J₀ (mass u) i (1/(grid n i-o)) / (grid n i-o) := by
  have h := pass_integral_right (base_good hmax hm D i) (base_good hmax hm D i.rev)
    ho zero_lt_one
  rw [← passing_one (mass u) D i]
  unfold passCost at h ⊢
  simp only [exponent, passing, forward, backward, k, ell, div_one, sub_self, zero_mul,
    sub_zero, base] at h ⊢
  exact h

end WeightedHilbert.Regular
