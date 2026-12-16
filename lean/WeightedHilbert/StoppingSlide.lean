import WeightedHilbert.Stopping

/-! # The slope argument in Section 6.4 -/
noncomputable section
open Set
namespace WeightedHilbert.Stopping

lemma ell_nonneg {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) : 0 ≤ ell p := by
  unfold ell
  exact sub_nonneg.mpr ((le_div_iff₀ hp.1).mpr (by simpa using hp.2))

lemma w_pos {p u : ℝ} (hp : 0 < p) (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < w p u := by
  have hh : 0 < 1 - (1-p)*u := by nlinarith [mul_pos hp hu.1, hu.2]
  exact div_pos (mul_pos hp hu.1) hh

lemma w_le {p u : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    w p u ≤ u := by
  have hh : 0 < 1 - (1-p)*u := by nlinarith [mul_pos hp.1 hu.1, hu.2]
  apply (div_le_iff₀ hh).mpr
  rw [mul_comm p u]
  exact mul_le_mul_of_nonneg_left (by nlinarith [hp.2, hu.2]) hu.1.le

lemma sub_w {p u : ℝ} (hp : 0 < p) (hu : u ∈ Ioo (0 : ℝ) 1) :
    u - w p u = ell p * w p u * (1-u) := by
  have hh : 0 < 1 - (1-p)*u := by nlinarith [mul_pos hp hu.1, hu.2]
  apply mul_right_cancel₀ hh.ne'
  have hw : w p u * (1 - (1 - p)*u) = p*u := div_mul_cancel₀ _ hh.ne'
  rw [sub_mul, hw, mul_right_comm (ell p * w p u), mul_assoc (ell p), hw]
  unfold ell
  field_simp
  ring

theorem slide_tail {s t tb : Ray} {p q : ℝ} (hs : Good s p) (hslope : Slope s)
    (h : Slide s t tb p q) : Tail s t tb p q := by
  intro u hu hw
  obtain ⟨z, hz, hbound⟩ := h u hu hw
  have hpos := w_pos hs.ratio.1 hu
  have hs1 := hslope _ _ hpos.le hz.1 (hz.2.trans hu.2.le)
  have hi : z - w p u ≤ ell p * w p u * (1 - w p u) := by
    calc
      _ ≤ u - w p u := sub_le_sub hz.2 le_rfl
      _ = ell p * w p u * (1-u) := sub_w hs.ratio.1 hu
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left (w_le hs.ratio hu) 1)
        (mul_nonneg (ell_nonneg hs.ratio) hpos.le)
  have hξ := mul_le_mul_of_nonneg_left hi hs.ξ_nonneg
  linarith

end WeightedHilbert.Stopping
