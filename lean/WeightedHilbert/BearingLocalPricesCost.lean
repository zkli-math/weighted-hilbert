import WeightedHilbert.BearingLocal

/-!
# Passing and stopping with arbitrary positive widths

The profile log(1 + (d/t)²) has integral 2πd. Inversion about its
site gives the integrated stopping cost 2π/d. Passing a closer site
costs at most four times its profile divided by the squared separation.
-/
noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace WeightedHilbert.Bearing.Band.Local

namespace Pricing
open Real

def visit (p d z : ℝ) : ℝ := log (1+(d/(z-p))^2)

lemma visit_pos {p d z : ℝ} (hd : 0 < d) (hz : z ≠ p) : 0 < visit p d z :=
  log_pos (lt_add_of_pos_right _ (sq_pos_of_ne_zero
    (div_ne_zero hd.ne' (sub_ne_zero.mpr hz))))

lemma visit_integral (p : ℝ) {d : ℝ} (hd : 0 < d) :
    Integrable (visit p d) ∧ (∫ z, visit p d z) = 2*π*d := by
  let f (y : ℝ) := log (y^2+d^2) - log (y^2)
  obtain ⟨hi,he⟩ := LogIntegral.vertical hd.le
  have ha : (fun z => f (z-p)) =ᵐ[volume] visit p d := by
    filter_upwards [show ∀ᵐ z : ℝ, z ≠ p by simp [ae_iff]] with z hz
    have hn := sub_ne_zero.mpr hz
    unfold f
    rw [visit,← log_div (by positivity : (z-p)^2+d^2 ≠ 0) (pow_ne_zero 2 hn),
      add_div,div_self (pow_ne_zero 2 hn),div_pow]
  exact ⟨(hi.comp_sub_right p).congr ha,(integral_congr_ae ha.symm).trans
    ((integral_sub_right_eq_self f p).trans he)⟩

lemma stop_value {p d z : ℝ} (hd : 0 < d) (hz : z ≠ p) :
    Stopping.F (visit p d z) = visit 0 d⁻¹ (Phase.mobius p z) := by
  have hn := sub_ne_zero.mpr hz
  have he : 1-(1+(d/(z-p))^2)⁻¹ = (1+((z-p)/d)^2)⁻¹ := by
    field_simp
    ring
  rw [Stopping.F,visit,exp_neg,exp_log (by positivity),he,log_inv,neg_neg,
    visit,Phase.mobius,sub_zero,inv_div_inv,← neg_sub z p,neg_div,neg_sq]

lemma stop_integral (p : ℝ) {d : ℝ} (hd : 0 < d) :
    Integrable (fun z => Stopping.F (visit p d z)/(z-p)^2) ∧
      (∫ z, Stopping.F (visit p d z)/(z-p)^2) = 2*π/d := by
  obtain ⟨hi,he⟩ := visit_integral 0 (inv_pos.mpr hd)
  obtain ⟨hi',he'⟩ := Phase.mobius_integral p hi
  have ha : (fun z => Stopping.F (visit p d z)/(z-p)^2) =ᵐ[volume]
      (fun z => visit 0 d⁻¹ (Phase.mobius p z)/(z-p)^2) := by
    filter_upwards [show ∀ᵐ z : ℝ, z ≠ p by simp [ae_iff]] with z hz
    rw [stop_value hd hz]
  exact ⟨hi'.congr ha.symm,(integral_congr_ae ha).trans
    (he'.trans (he.trans (div_eq_mul_inv _ _).symm))⟩

lemma pass_bound (p q d z : ℝ) :
    (if |z-q| < |z-p| then visit q d z else 0)/(z-p)^2 ≤
      (4/|q-p|^2) * visit q d z := by
  have hv : 0 ≤ visit q d z := log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
  split_ifs with h
  · have hn : q ≠ p := fun e => h.ne (by rw [e])
    have hp : 0 < (z-p)^2 := by
      rw [← sq_abs]
      exact pow_pos ((abs_nonneg _).trans_lt h) _
    have hh : |q-p| ≤ 2 * |z-p| := by
      have ht := abs_sub_le q z p
      rw [abs_sub_comm q z] at ht
      linarith
    have hh' := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2 * |z-p|)).mpr hh
    rw [mul_pow,sq_abs (z-p)] at hh'
    rw [← mul_div_right_comm,div_le_div_iff₀ hp
      (pow_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) _)]
    refine (mul_le_mul_of_nonneg_left hh' hv).trans_eq ?_
    ring
  · rw [zero_div]
    exact mul_nonneg (by positivity) hv

end Pricing

end WeightedHilbert.Bearing.Band.Local
