import WeightedHilbert.BearingInterIncoming

/-!
# Interaction on the original selected blocks

Section 3.2 of the phase note. The shape estimate pays for the original
gap errors, the entrance loss pays for the fourth powers, and the
integrated reverse estimate pays for the remaining mixed term.
-/
noncomputable section
open MeasureTheory Finset
namespace WeightedHilbert.Bearing
open Profile
open scoped Classical

variable {m n : ℕ} {f : Tab.Data.Files} {a μ : ℝ} {x b : Fin n → ℝ}
  {u : Fin n → ℂ} {s : Finset (Block b)}

namespace Inter

lemma distortion_sum (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (hc : Crossing a μ) (hn : 1 ≤ n) (hx : StrictMono x) (hb : Nearest x b)
    (u : Fin n → ℂ) (s : Finset (Block b)) :
    (∑ A ∈ s, weightB u A * errB x A) ≤ 10^18 * defect x b u μ := by
  refine le_trans ?_ ((stability hr ht hc hn hx hb u).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (le_abs_self _) _) (by positivity)))
  unfold Profile.distance
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun A _ _ => sum_nonneg fun _ _ => A.contribution_nonneg hx hb.toAdmissible u a _))
  refine sum_le_sum fun A _ => ?_
  rw [errB,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma split_charges (x b : Fin n → ℝ) (u : Fin n → ℂ) (s : Finset (Block b)) :
    (∑ B ∈ s, weightB u B * chargeB x s B) =
      (∑ B ∈ s, weightB u B * errB x B) +
      ((∑ B ∈ s, ∑ A ∈ s.erase B, weightB u B * fourth x A B) +
        ∑ B ∈ s, ∑ A ∈ s.erase B, weightB u B * (errB x A * second x A B)) := by
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun B _ => ?_
  rw [chargeB,mul_add,mul_sum,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun A _ => ?_
  rw [← mul_add]
  rfl

def totalCost (a : ℝ) :=
  10^18 + (1000*100^4)*RateTravel.blockConstant a + receiveCost*(10^9+10^18)

theorem totalCost_pos (hc : Crossing a μ) : 0 < totalCost a := by
  have ht := RateTravel.blockConstant_pos hc.test
  have hr := receiveCost_pos
  unfold totalCost
  positivity

theorem interaction_bound (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (hc : Crossing a μ) (hn : 1 ≤ n) (hx : StrictMono x) (hb : Nearest x b)
    (hs : Selected x b u s) :
    (∑ B ∈ s, weightB u B * chargeB x s B) ≤ totalCost a * defect x b u μ := by
  obtain ⟨y,hy,hyb,hcl,hmove⟩ :=
    Compression.exists_closed phaseIdentity phaseMaximum hx hb (mass_nonneg u)
  obtain ⟨p,he⟩ := Rate.closed_plan hr ht hc.test hn hy hyb hcl u
  have hgap : Rate.loss μ y b u ≤ defect x b u μ := sub_le_sub_left
    ((le_abs_self _).trans ((abs_H_le_energy phaseIdentity phaseMaximum hx.injective u).trans hmove)) _
  have h₀ := distortion_sum hr ht hc hn hx hb u s
  have h₁ := RateTravel.blockTravel_bound hr ht hc.test hn hy hyb hcl u
  rw [hc.at_min] at h₁
  have h₂ := (fourth_sum hx hb.toAdmissible hy hcl hs).trans
    (mul_le_mul_of_nonneg_left (h₁.trans
      (mul_le_mul_of_nonneg_left hgap (RateTravel.blockConstant_pos hc.test).le)) (by norm_num))
  have h₃ : (∫ z, p.err z) ≤ 10^9 * defect x b u μ :=
    le_trans (le_add_of_nonneg_right (sum_nonneg fun i _ => Rate.omitted_nn p i))
      ((Rate.loss_bounds p hc hy hyb.toAdmissible).trans
        (mul_le_mul_of_nonneg_left hgap (by norm_num)))
  have h₄ := (incoming_sum p hc hx hb.toAdmissible hy hyb.toAdmissible hcl he hs).trans
    (mul_le_mul_of_nonneg_left (add_le_add h₃ h₀) receiveCost_pos.le)
  rw [split_charges]
  exact (add_le_add h₀ (add_le_add h₂ h₄)).trans_eq (by unfold totalCost; ring)

end Inter

/-- The two interactions and the original distortion are controlled
uniformly for every selected family, including the empty one. -/
theorem interaction (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (hc : Crossing a μ) : Interaction μ := by
  refine ⟨Inter.totalCost a,Inter.totalCost_pos hc,?_⟩
  intro n x b u s hn hx hb hs
  exact ⟨Inter.layout hx hb.toAdmissible hs,
    Inter.interaction_bound hr ht hc (by omega) hx hb hs⟩

end WeightedHilbert.Bearing
