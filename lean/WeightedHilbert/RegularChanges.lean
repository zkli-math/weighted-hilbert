import WeightedHilbert.RegularChangesGap
import WeightedHilbert.RegularExact
import WeightedHilbert.StringsEntry

/-!
# Regular strings, Sections 8.3 and 8.4

The unscaled comparisons away from zero and the special estimate at
zero imply the entry inequalities. The differential estimates and entry
inequalities then give all the requirements on the regular rows.
-/
noncomputable section
open Set
namespace WeightedHilbert.RegularChanges
open Stopping Strings Regular

variable {n : ℕ} {v : Fin n → ℂ} {a μ D : ℝ} {raw E : Ends} {t tb : Ray}

/-- The last two rows of the comparisons in Appendix C.3, with the
unmodified and unscaled end data. -/
def BroadEntry (raw : Ends) (t tb : Ray) : Prop :=
  B t tb 1 1 ≤ raw.M 1 / σ ∧
    ∀ y ∈ Icc (1/200 : ℝ) 1, B t tb y 1 ≤ raw.Z 1 (w σ y) / (1-(1-σ)*y)

lemma w_small {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) (1/200)) :
    w σ y ∈ Icc (0 : ℝ) (1/1000) := by
  have hd : 0 < 1-(1-σ)*y := by unfold σ; linarith [hy.2]
  refine ⟨div_nonneg (mul_nonneg sigma_pos.le hy.1.le) hd.le, ?_⟩
  apply (div_le_iff₀ hd).mpr
  unfold σ
  linarith [hy.2]

lemma small_entry_iff (hz : ∀ z ∈ Icc (0 : ℝ) (1/1000), (1-z)*E.Z 1 z = D)
    {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) (1/200)) :
    (1-(1-σ)*y) * B t tb y 1 ≤ E.Z 1 (w σ y) ↔ (1-y) * B t tb y 1 ≤ D := by
  have hd : 0 < 1-(1-σ)*y := by unfold σ; linarith [hy.2]
  have h : 0 < 1-w σ y := by linarith [(w_small hy).2]
  have he : (1-w σ y)*(1-(1-σ)*y) = 1-y := by
    rw [w, sub_mul, div_mul_cancel₀ _ hd.ne']
    ring
  rw [← hz _ (w_small hy), ← he, mul_assoc, mul_le_mul_iff_right₀ h]

/-- The two ranges overlap at the cutoff. At y = 1 the scaled
argument is exactly one. -/
theorem regular_entry (hm : raw.M 1 ≤ E.M 1)
    (hZ : ∀ z ∈ Icc (0 : ℝ) 1, raw.Z 1 z ≤ E.Z 1 z)
    (hz : ∀ z ∈ Icc (0 : ℝ) (1/1000), (1-z)*E.Z 1 z = D)
    (hsmall : ∀ y ∈ Ioc (0 : ℝ) (1/200), (1-y) * B t tb y 1 ≤ D)
    (hlarge : BroadEntry raw t tb) : RegularEntry E t tb := by
  constructor
  · rw [mul_comm]
    exact ((le_div_iff₀ sigma_pos).mp hlarge.1).trans hm
  intro y hy
  rcases le_total y (1/200) with h|h
  · exact (small_entry_iff hz ⟨hy.1,h⟩).mpr (hsmall y ⟨hy.1,h⟩)
  have hd : 0 < 1-(1-σ)*y := by unfold σ; linarith [hy.2]
  have hw : w σ y ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (mul_nonneg sigma_pos.le hy.1.le) hd.le, (div_le_one hd).mpr ?_⟩
    linarith [hy.2]
  rw [mul_comm]
  exact ((le_div_iff₀ hd).mp (hlarge.2 y ⟨h,hy.2⟩)).trans (hZ _ hw)

/-- All local requirements follow from the exact solution, two
smooth estimates per gap, and the entry estimates for the first site. -/
theorem rows_of_phase (hmax : IsPhaseMax (grid n) 1 v)
    (hm : ∀ i, 0 < mass v i) (hD : Common E D)
    (hbudget : ∀ i, (ray (mass v) D i).T + (ray (mass v) D i.rev).T ≤ 2 * Real.pi * μ)
    (hs : ∀ i j : Fin n, i.val + 1 = j.val → Smooth (mass v) D i j)
    (he : ∀ i : Fin n, i.val = 0 →
      RegularEntry E (ray (mass v) D i) (ray (mass v) D i.rev)) :
    RegularRows E μ (ray (mass v) D) where
  good i _ hp := good hmax hm hD.D_pos i (hs i) hp
  slope i := slope hmax hm hD.D_pos i (hs i)
  budget := hbudget
  last _ hi := outward hD hi
  entry := he
  next i j hij _ _ hp hq := first_slide hmax hm hij (hs i j hij) hp hq

/-- Use the exact budget (8.7) derived from the grid equations. -/
theorem rows (hQ : ∀ u : Fin n → ℂ, H (grid n) u ≤
      ∑ i, (μ - a * endWeight n i) * mass u i)
    (hsol : ∀ i, cauchy (grid n) v 1 (grid n i) =
      ((μ - a * endWeight n i : ℝ) : ℂ) * v i)
    (hm : ∀ i, 0 < mass v i) (href : ∀ i, mass v i.rev = mass v i)
    (hD : Common E (2 * Real.pi * a))
    (hs : ∀ i j : Fin n, i.val + 1 = j.val → Smooth (mass v) (2 * Real.pi * a) i j)
    (he : ∀ i : Fin n, i.val = 0 → RegularEntry E
      (ray (mass v) (2 * Real.pi * a) i) (ray (mass v) (2 * Real.pi * a) i.rev)) :
    RegularRows E μ (ray (mass v) (2 * Real.pi * a)) := by
  have hmax := phase_max_of_solution hQ hsol
  exact rows_of_phase hmax hm hD (fun i => (exact_budget hmax hsol hm href i).le) hs he

end WeightedHilbert.RegularChanges
