import WeightedHilbert.ProfileScales

/-!
# Stability on all the marked blocks

For each block, compare the vector of square roots of the weights to
the prescribed one with the same total mass. Add the sum of the
relative distortions of the original gaps, multiplied by this mass.
The constant is chosen for convenience.
-/
noncomputable section
open Finset
namespace WeightedHilbert.Profile

variable {n m : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {a μ : ℝ} {f : Tab.Data.Files}

def distance (x b : Fin n → ℝ) (u : Fin n → ℂ) (a : ℝ) :=
  ∑ R : Block b, ∑ I, R.contribution x u a I

theorem distance_nonneg (hx : StrictMono x) (hb : Admissible x b) (u : Fin n → ℂ)
    (a : ℝ) : 0 ≤ distance x b u a :=
  sum_nonneg fun R _ => sum_nonneg fun _ _ => R.contribution_nonneg hx hb u a _

theorem stability (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (h : Crossing a μ) (hn : 1 ≤ n) (hx : StrictMono x) (hb : Nearest x b) (u : Fin n → ℂ) :
    distance x b u a ≤ 10^18 * (μ * W b u - |H x u|) := by
  obtain ⟨p⟩ := Gap.plan_of_checks hr ht h.test hn hx hb u
  have h₁ := sum_le_sum (s := univ) fun R _ => Block.combined R p h.test hx hb.toAdmissible
  rw [← mul_sum] at h₁
  have h₂ := (Block.sum_le hb.pos (charge_nonneg p hx hb.toAdmissible)).trans
    (charges p h hx hb.toAdmissible)
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2500000)).trans ?_)
  exact le_of_eq (by ring)

end WeightedHilbert.Profile
