import WeightedHilbert.BearingPolarBlock

/-!
# From consecutive phases at a maximum to the full estimate

Sections 3.1 and 5 of the companion note. The hypothesis Reduced
supplies only an estimate between consecutive sites at fixed-modulus
maximizers on selected blocks. The conclusion covers arbitrary
complex coefficients on the original configuration.
-/
noncomputable section
open Finset
open scoped Classical
namespace WeightedHilbert.Bearing
open Profile

namespace Polar
variable {n : ℕ} {x b : Fin n → ℝ} {u v : Fin n → ℂ} {a μ C : ℝ}
    {T : Block b → ℝ}

lemma sum_adjacentCost (p : Partner x b μ u v) (T : Block b → ℝ) :
    (∑ B : Block b, adjacentCost x u T B) =
      ∑ B ∈ retained x b u, weightB v B * T B := by
  have hf : univ.filter (fun B => B ∈ retained x b u) = retained x b u := by ext; simp
  unfold adjacentCost
  rw [← sum_filter,hf]
  exact sum_congr rfl fun B hB => by rw [p.total hB]

lemma Setup.total (h : Setup x b a μ) (p : Partner x b μ u v)
    (ht : estimates x b a u v T) (hc : 0 ≤ C)
    (he : ∑ B ∈ retained x b u, weightB v B * T B ≤ C * defect x b v μ) :
    (∑ B : Block b, blockError u a B (phaseChoice x u v a B)) ≤
      (10^57 + 10^33 * C) * defect x b u μ := by
  have h₁ := sum_le_sum (s := univ) fun B _ => h.block_bound p ht B
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_adjacentCost p] at h₁
  have h₂ := he.trans (mul_le_mul_of_nonneg_left p.cost hc)
  refine h₁.trans ((add_le_add (mul_le_mul_of_nonneg_left (h.sum_cost p) (by norm_num))
    (mul_le_mul_of_nonneg_left h₂ (by norm_num))).trans_eq ?_)
  ring

end Polar

/-- A phase estimate on all inputs, conditional on the two checks,
the crossing, and the adjacent-pair estimate on selected inputs. -/
theorem phase_of_reduced {m : ℕ} {f : Tab.Data.Files} {a μ : ℝ}
    (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (hc : Crossing a μ) (red : Reduced a μ) : PhaseEstimate a μ := by
  obtain ⟨C,hC,hred⟩ := red
  refine ⟨10^57 + 10^33 * C,by positivity,?_⟩
  intro n x b hn hx hb u
  have h := Polar.setup hr ht hc hn hx hb
  obtain ⟨v,p⟩ := h.exists_partner u
  obtain ⟨T,hT,he⟩ := hred hn hx hb p.selected p.max
  exact ⟨Polar.phaseChoice x u v a,h.choice_norm p,h.total p hT hC.le he⟩

end WeightedHilbert.Bearing
