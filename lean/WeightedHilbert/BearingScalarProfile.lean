import WeightedHilbert.BearingTests
import WeightedHilbert.RateProfiles

/-!
# The two model vectors used to test phase costs

Both vectors maximize the unit-background phase on their grid.
The uncorrected passing profiles depend only on their masses.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Bearing
open Regular Mixture

variable {a μ : ℝ} {k : ℕ}

theorem profile_bounds (hc : Crossing a μ) (hk : k = 42 ∨ k = 43) (i : Fin k) :
    3 ≤ mass (vector k a) i ∧ mass (vector k a) i ≤ 7 :=
  ⟨(Rate.profile hc hk).2 i,(Rate.profile hc hk).1.bound i⟩

theorem profile_pos (hc : Crossing a μ) (hk : k = 42 ∨ k = 43) (i : Fin k) :
    0 < mass (vector k a) i :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) (profile_bounds hc hk i).1

theorem profile_reflect (hc : Crossing a μ) (hk : k = 42 ∨ k = 43) (i : Fin k) :
    mass (vector k a) i.rev = mass (vector k a) i := by
  simp only [mass, (Rate.profile hc hk).1.reflect i, Complex.normSq_conj]

theorem profile_max (hc : Crossing a μ) (hk : k = 42 ∨ k = 43) :
    IsPhaseMax (grid k) 1 (vector k a) := by
  refine phase_max_of_solution ?_ (Rate.profile hc hk).1.solve
  intro u
  have he : regularLevel k a = μ := by
    rw [regularLevel,if_pos hk]
    rcases hk with rfl | rfl
    · exact hc.left
    · exact hc.right
  have h := coercive (by omega : 33 ≤ k) (by omega) hc.test u
  rw [he] at h
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _))) h

end WeightedHilbert.Bearing
