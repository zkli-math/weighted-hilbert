import WeightedHilbert.WarmupData
import WeightedHilbert.WarmupProfile

/-!
# The one-profile numerical bound

Appendix B. The explicit profile has 128 steps. Three finite checks in
WarmupData certify the stopping sum and both ends of 78 intervals for
the passing inequality. The two tails and the extension between the
endpoints are proved analytically.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert
open Warmup

theorem warmup :
    ∃ k : ℝ → ℝ, IntegrableOn k (Ioi 0) ∧ (∀ v, 0 < v → 0 < k v) ∧
    IntegrableOn (fun v => Stopping.F (k v) / v^2) (Ioi 0) ∧
    (∫ v in Ioi (0 : ℝ), Stopping.F (k v) / v^2) < 4.311 ∧
    ∀ y ∈ Ioc (0:ℝ) 1, (1+y) * ((∫ v in Ioi (0:ℝ), k v / (1 + y*v)^2) +
      (∫ v in Ioo (0:ℝ) (1/(2*y)), k v / (1-y*v)^2)) ≤ 5.707 := by
  have h := full_bounds check_cells
  refine ⟨profile cells, h.mass, h.pos, h.int, ?_, ?_⟩
  · apply lt_of_le_of_lt h.A
    apply lt_of_le_of_lt (add_le_add_left (interiorA_le check_cells) _)
    have h₁ : 1000000000 + (aBound start cells : ℝ) < 4311000000000 := by
      exact_mod_cast check_A
    unfold scaled D
    push_cast
    linarith only [h₁]
  · intro y hy
    rw [← kernel_eq h.mass hy.1]
    have hy' : y ∈ Ioc (Node.val ⟨0,1⟩) 1 := by simpa [Node.val] using hy
    exact (mul_le_mul_of_nonneg_left (h.J y hy.1) (by linarith [hy.1])).trans
      (grid_bound check_cells (by decide) check_grid hy')

end WeightedHilbert
