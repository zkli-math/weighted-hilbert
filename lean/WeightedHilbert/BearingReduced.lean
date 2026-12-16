import WeightedHilbert.BearingAdjacent
/-!
# The phase law for the selected rows

The local allowances are paid by the two interaction terms and the
signed deficit. All estimates hold at the original positions.
-/
noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace WeightedHilbert.Bearing
open Profile

variable {n : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {s : Finset (Block b)}
    {a μ C : ℝ}

lemma bound_sum (hs : Selected x b u s) (a μ C : ℝ) :
    (∑ B ∈ s, weightB u B * bound x u s a μ C B) =
      factor C * ((∑ B ∈ s, weightB u B * chargeB x s B) +
        ∑ B ∈ s, reserve x u s a μ C B) := by
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun B hB => ?_
  rw [bound,mul_left_comm,mul_add,mul_div_cancel₀ _ (hs.positive B hB).ne']

theorem reduce (law : ArgumentLaw) (hc : Crossing a μ) (cover : Cover a μ)
    (interaction : Interaction μ) : Reduced a μ := by
  obtain ⟨C,hC,prices⟩ := cover
  obtain ⟨K,hK,hrow⟩ := interaction
  have hc₀ : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hf : 0 < factor C := by unfold factor; positivity
  refine ⟨factor C * (K + (2*Real.pi + C*K)),by positivity,?_⟩
  intro n x b u s hn hx hb hs hm
  obtain ⟨hl,hg⟩ := hrow hn hx hb hs
  refine ⟨bound x u s a μ C,?_,?_⟩
  · intro B hB
    obtain ⟨hr,g,hp,hq⟩ := prices hl B hB
    exact block_estimate law hc hx hb.pos hs hm hl hB hC hr hp hq
  · have hp : ∀ B ∈ s, ∀ i, Paid (x (B.site i)) (bill x s B a i) := by
      intro B hB i
      obtain ⟨_,g,hh,_⟩ := prices hl B hB
      exact (hh i).2.1
    have he := reserve_total hc hx hb.pos hs hm hp C
    rw [bound_sum hs,mul_assoc (factor C),add_mul,add_mul,mul_assoc C]
    exact mul_le_mul_of_nonneg_left
      (add_le_add hg (he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg hc₀.le)))) hf.le

end WeightedHilbert.Bearing
