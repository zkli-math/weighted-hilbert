import WeightedHilbert.BearingBandOutPairs

/-!
# The part of the short-range sum outside common marked blocks

We count neighbors by index on the original list. Only the estimate
for the fourth powers uses the shortened positions. In particular the
width of the band is independent of that change of positions.
-/
noncomputable section
namespace WeightedHilbert.Bearing.Band
open Finset Profile
open scoped Classical

variable {m n K : ℕ} {f : Tab.Data.Files} {x y b : Fin n → ℝ} {a μ t : ℝ}

namespace Out

theorem near_card (hK : 1 ≤ K) (i : Fin n) : (univ.filter (near K i)).card ≤ 3*K := by
  refine (card_le_card_of_injOn (s := univ.filter (near K i)) (t := range (3*K))
    (fun j => j.val + K - i.val) ?_ ?_).trans (by rw [card_range])
  · intro j hj
    obtain ⟨hl,hr⟩ := (mem_filter.mp hj).2
    change j.val + K - i.val ∈ range (3*K)
    rw [mem_range]
    omega
  · intro j hj k hk h
    obtain ⟨hj₁,hj₂⟩ := (mem_filter.mp hj).2
    obtain ⟨hk₁,hk₂⟩ := (mem_filter.mp hk).2
    dsimp only at h
    omega

theorem local_sum (hb : ∀ i, 0 < b i) (u : Fin n → ℂ) (hK : 1 ≤ K) (ht : 0 < t) :
    (∑ i, ∑ j, localCost b u K t i j) ≤ 3*((K:ℝ)*t*W b u) := by
  rw [W,weight,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold localCost
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have h : ((univ.filter (near K i)).card:ℝ) ≤ 3*K := by exact_mod_cast near_card hK i
  exact (mul_le_mul_of_nonneg_right h (mul_nonneg ht.le (size_nonneg hb u i))).trans_eq
    (by unfold Profile.sizeOf; ring)

def expense (a : ℝ) :=
  4*10^8 + 43*RateTravel.stretch^3 * RateTravel.blockConstant a

lemma expense_pos (hc : Crossing a μ) : 0 < expense a := by
  have hp := RateTravel.stretch_pos
  have ha := RateTravel.blockConstant_pos hc.test
  unfold expense
  positivity

theorem fee_sum (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (h : Polar.Setup x b a μ) (hy : StrictMono y) (hyb : Nearest y b) (hc : ClosedGaps n y b)
    (u : Fin n → ℂ) (hmove : energy x (mass u) 0 ≤ energy y (mass u) 0) :
    (∑ i, ∑ j, fee x y b u i j) ≤ expense a * defect x b u μ := by
  have hp := RateTravel.stretch_pos
  have ha := RateTravel.blockConstant_pos h.crossing.test
  have hfree := (free_sum h.mono h.nearest.toAdmissible u).trans
    (mul_le_mul_of_nonneg_left (h.outside_le u) (by norm_num))
  have h₁ := RateTravel.blockTravel_bound hr ht h.crossing.test
    (le_trans (by decide : 1 ≤ 2) h.count) hy hyb hc u
  rw [h.crossing.at_min] at h₁
  have hgap : μ * W b u - energy y (mass u) 0 ≤ defect x b u μ :=
    sub_le_sub_left ((le_abs_self _).trans
      ((abs_H_le_energy phaseIdentity phaseMaximum h.mono.injective u).trans hmove)) _
  have hmarked := (marked_sum h.nearest.pos y u).trans
    (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left hgap ha.le)) (by positivity))
  simp only [fee,sum_add_distrib]
  exact (add_le_add hfree hmarked).trans_eq (by unfold expense; ring)

theorem abs_le (hx : StrictMono x) (hb : Admissible x b)
    (hy : StrictMono y) (hc : ClosedGaps n y b) (u : Fin n → ℂ) (K : ℕ)
    (ht : 0 < t) :
    |partialSum x u K - grouped x b u K| ≤ 2 * ∑ i, ∑ j, cost x y b u K t i j := by
  rw [diff_eq hb.pos]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he := sum_le_sum (s := univ) fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun j _ =>
      pair_bound hx hb hy hc u K ht i j)
  simp only [sum_add_distrib] at he
  refine he.trans_eq ?_
  rw [sum_comm (f := fun i j => cost x y b u K t j i),two_mul]

theorem total (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (h : Polar.Setup x b a μ) (u : Fin n → ℂ) (hK : 1 ≤ K) (ht' : 0 < t) :
    |partialSum x u K - grouped x b u K| ≤
      (6 + 2 * expense a) * ((K:ℝ)*t*W b u + defect x b u μ / t^3) := by
  obtain ⟨y,hy,hyb,hc,hmove⟩ :=
    Compression.exists_closed phaseIdentity phaseMaximum h.mono h.nearest (mass_nonneg u)
  have hl := local_sum h.nearest.pos u hK ht'
  have hf := div_le_div_of_nonneg_right (fee_sum hr ht h hy hyb hc u hmove)
    (pow_pos ht' 3).le
  have hu := abs_le h.mono h.nearest.toAdmissible hy hc u K ht'
  simp only [cost,sum_add_distrib,← sum_div] at hu
  have hw := W_nonneg h.nearest.toAdmissible u
  have hp := expense_pos h.crossing
  have hm := h.defect_nn u
  rw [mul_div_assoc] at hf
  refine hu.trans ((mul_le_mul_of_nonneg_left (add_le_add hl hf) (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  linarith only [show 0 ≤ expense a * ((K:ℝ)*t*W b u) by positivity,
    div_nonneg hm (pow_pos ht' 3).le]

end Out

/-- The constant is uniform in the original list, its length, the complex
coefficients, the index cutoff and the splitting parameter. -/
theorem outer (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (hc : Crossing a μ) : Outer μ := by
  have hp := Out.expense_pos hc
  refine ⟨6 + 2 * Out.expense a,by positivity,?_⟩
  intro n x b hn hx hb u K t hK hs _
  exact Out.total hr ht (Polar.setup hr ht hc hn hx hb) u hK hs

end WeightedHilbert.Bearing.Band
