import WeightedHilbert.BearingScalarView

/-!
# Scalar prices for testing the original positions

These are the two estimates in Lemma 4.1 of the phase note.
The distance in the exterior bound can be any lower bound allowed
by the two endpoints, including the limiting value of one spacing.
-/
noncomputable section
namespace WeightedHilbert.Bearing

namespace Scalar

theorem other_bound {a μ : ℝ} (hc : Crossing a μ) {k : ℕ} {A : Row k} {t d : ℝ}
    (h : Sound A) (hd : A.h ≤ d) (ht : away A t t d) :
    Paid t (A.passes a t) ∧ price t (A.passes a t) ≤ 10^13*A.h/d^2 ∧
      (2*A.h ≤ d → |price t (A.passes a t) - D a * A.outside t| ≤
        10^13 * expense A d) := by
  have hp := h.hp
  have hp' := hp.trans_le hd
  obtain ⟨o,u,hv⟩ := view hc h hd ht
  have hy := div_pos hp' hp
  refine ⟨(passes_eq hc h.active hp t).1,?_,?_⟩
  · rw [hv.pay]
    have hb := (abs_le.mp (row_bound hc h.active hy hv.dist hv.lo)).2
    refine (div_le_div_of_nonneg_right hb hp.le).trans ?_
    have he : 137600 / (d/A.h)^2 / A.h = 137600 * A.h / d^2 := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) hp.le) (by positivity)
  · intro hd'
    have hnorm : 2 ≤ d/A.h := (le_div_iff₀ hp).mpr hd'
    have hcost := row_response hc h hnorm hv.dist hv.lo hv.close
    have hout : D a * A.outside t = (D a * response (span A) o) / A.h := by
      rw [← hv.outside]
      field_simp
    rw [hv.pay,hout,← sub_div,abs_div,abs_of_pos hp]
    refine (div_le_div_of_nonneg_right hcost hp.le).trans_eq ?_
    unfold expense
    field_simp

end Scalar

/-- The scalar estimates use only the two active vectors at the crossing. -/
theorem scalarPrices_of_crossing {a μ : ℝ} (hc : Crossing a μ) :
    ∃ C, ScalarPrices a μ C := by
  exact ⟨10^13,by norm_num, fun h => Scalar.own_bound hc h,
    fun h hd ht => Scalar.other_bound hc h hd ht⟩

end WeightedHilbert.Bearing
