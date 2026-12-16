import WeightedHilbert.BearingFillMixed

/-!
# Disjoint intervals in the phase estimate

The local scalar and mixed prices suffice for the global cover. The same
nonnegative scalar remainder pays for the missing angular contribution.
Only the final squaring of the error requires the smallness assumption.
-/
noncomputable section
namespace WeightedHilbert.Bearing
open Profile Finset MeasureTheory
open scoped Classical

namespace Fill

lemma square_error {E A K u t : ℝ} (ht : t ≤ 1) (hu : u^2 ≤ 20000*t)
    (he : |E| ≤ A*t + 4*K*u) :
    E^2 ≤ (2*A^2 + 640000*K^2)*t := by
  have hn : 0 ≤ t := by linarith only [hu,sq_nonneg u]
  have ht' : t^2 ≤ t := by nlinarith only [ht,hn]
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hs
  linarith only [hs,sq_nonneg (A*t-4*K*u),mul_le_mul_of_nonneg_left hu (sq_nonneg K),
    mul_le_mul_of_nonneg_left ht' (sq_nonneg A)]

def angleBound (a K : ℝ) := 2*(2*K+600000*D a+4)^2 + 640000*K^2

theorem mixed {a μ K : ℝ} {n : ℕ} {x b : Fin n → ℝ} {s : Finset (Block b)} {T : Block b}
    (hc : Crossing a μ) (hmx : MixedPrices a K) (h : Layout x b s) (ht : T ∈ s)
    (hs : chargeB x s T + (∑ r, hole x s T a r) ≤ 1)
    (i j : Fin T.len) (hij : i.val+1 = j.val) :
    Integrable (weighted (x (T.site i)) (x (T.site j)) (bill x s T a i) (bill x s T a j)) ∧
    (angle (x (T.site i)) (x (T.site j)) (bill x s T a i) (bill x s T a j) -
      (reference a i j + 2 * Real.pi * (shift a i - shift a j))) ^ 2 ≤
      angleBound a K * (chargeB x s T + ∑ r, hole x s T a r) := by
  obtain ⟨hi,he⟩ := mixed_total hc hmx h ht i j hij
  have hg := sum_nonneg (s := Finset.univ) fun r _ => hole_nn hc h ht r
  refine ⟨hi, square_error hs ?_ he⟩
  exact (mixed_sum h ht i).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hg) (by norm_num))

end Fill

/-- Sections 4 and 5 of the phase note, conditional on the individual row prices. -/
theorem cover {a μ C K : ℝ} (hc : Crossing a μ) (hsc : ScalarPrices a μ C)
    (hmx : MixedPrices a K) : Cover a μ := by
  let G := max 1 (max (1000*|2*Real.pi*μ|+8*C) (Fill.angleBound a K))
  have hl : 1000*|2*Real.pi*μ|+8*C ≤ G := (le_max_left _ _).trans (le_max_right _ _)
  have hr : Fill.angleBound a K ≤ G := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨G,le_max_left _ _,?_⟩
  intro n x b s h T ht
  have hnn := Fill.charge_nn h ht
  refine ⟨hnn,Fill.hole x s T a,?_,?_⟩
  · intro i
    obtain ⟨hn,hi,he⟩ := Fill.scalar hc hsc h ht i
    exact ⟨hn,hi,he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hl hnn))⟩
  · intro hs i j hij
    obtain ⟨hi,he⟩ := Fill.mixed hc hmx h ht hs i j hij
    have hg := sum_nonneg (s := Finset.univ) fun r _ => Fill.hole_nn hc h ht r
    exact ⟨hi,he.trans (mul_le_mul_of_nonneg_right hr (add_nonneg hnn hg))⟩

end WeightedHilbert.Bearing
