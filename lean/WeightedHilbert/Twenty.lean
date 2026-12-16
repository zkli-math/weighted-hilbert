import WeightedHilbert.Pair
import WeightedHilbert.TwentyValues
import WeightedHilbert.Warmup
import WeightedHilbert.OneProfile

/-!
# Standalone bounds from Sections 3 and 5

The lower estimate tests the necessary insertion inequality on one
twenty-site vector. The upper estimate uses the one-profile construction
of Appendix B. Neither calculation requires the sharp crossing or the
large table.
-/
noncomputable section
namespace WeightedHilbert
namespace Twenty

def ratio : ℝ :=
  (H (grid 20) u + 2 * Real.sqrt (diag 20 u * (Complex.normSq (∑ i, u i)/21))) /
    W (fun _ => 1) u

theorem ratio_bounds : 3.15007 < ratio ∧ ratio < 3.15008 := by
  rw [ratio, hilbert_value, diag_value, B_value, weight_sum]
  constructor
  · rw [lt_div_iff₀ (by norm_num), ← sub_lt_iff_lt_add', ← div_lt_iff₀' (by norm_num),
      Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [div_lt_iff₀ (by norm_num), ← lt_sub_iff_add_lt', ← lt_div_iff₀' (by norm_num),
      Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num

theorem ratio_le {c : ℝ} (hc : Works c) : ratio ≤ c := by
  obtain ⟨a,ha,h⟩ := insertion hc
  have hm := h.modelBound 20 u
  rw [model, mass_sum, show (↑(20:ℕ):ℝ)+1 = 21 by norm_num] at hm
  have he : Complex.normSq (∑ i, u i) / (a*21) =
      (Complex.normSq (∑ i, u i)/21) / a := by rw [div_div, mul_comm (21:ℝ)]
  rw [he] at hm
  have hv : 0 ≤ diag 20 u := by rw [diag_value]; norm_num
  have hb : 0 ≤ Complex.normSq (∑ i, u i)/21 := by rw [B_value]; norm_num
  rw [ratio, weight_sum, div_le_iff₀ (by norm_num)]
  linarith only [Pair.mean_bound ha hv hb, hm]

end Twenty

theorem Works.gt315007 {c : ℝ} (h : Works c) : 3.15007 < c :=
  Twenty.ratio_bounds.1.trans_le (Twenty.ratio_le h)

theorem works_10018_div_pi : Works (10.018 / Real.pi) := by
  obtain ⟨g,hg,hpos,hs,hA,hJ⟩ := warmup
  have h : OneProfile.Bounds g 5.707 := ⟨by norm_num,hg,hpos,hs,hJ⟩
  apply h.works
  rw [mul_div_cancel₀ _ Real.pi_pos.ne']
  linarith only [hA]

theorem works_below_319 : ∃ c < (3.19 : ℝ), Works c := by
  refine ⟨10.018 / Real.pi, ?_, works_10018_div_pi⟩
  rw [div_lt_iff₀ Real.pi_pos]
  linarith only [Real.pi_gt_d4]

end WeightedHilbert
