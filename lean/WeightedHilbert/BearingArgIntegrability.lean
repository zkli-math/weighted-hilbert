import WeightedHilbert.BearingArgRoots

/-!
# Absolute convergence of the two-site integral

The kernel on either half-line is dominated by the square kernel at
the nearer pole times the distance between the two poles. Thus the two
individual site integrals give a global integrable majorant.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators Classical
namespace WeightedHilbert.Bearing

namespace Argument

lemma nearer {p q z : ℝ} (hpq : p < q) :
    z < (p+q)/2 ↔ (z-p)^2 < (z-q)^2 := by
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  have h : (z-q)^2 - (z-p)^2 = (q-p)*(p+q-z*2) := by ring
  rw [← sub_pos,← sub_pos (a := (z-q)^2),h]
  exact (mul_pos_iff_of_pos_left (sub_pos.mpr hpq)).symm

lemma kernel_eq {p q z : ℝ} (hp : z ≠ p) (hq : z ≠ q) :
    kernel p q z = (q-p)/((z-p)*(z-q)) := by
  unfold kernel
  field_simp [sub_ne_zero.mpr hp,sub_ne_zero.mpr hq]
  ring

private lemma estimate {p q z d K : ℝ} (f : ℝ)
    (hd : 0 ≤ d) (hp : z ≠ p) (hc : |z-p| ≤ |z-q|)
    (hk : |K| = d/(|z-p| * |z-q|)) :
    ‖K * f‖ ≤ d * ‖f/(z-p)^2‖ := by
  have hd' : (z-p)^2 ≤ |z-p| * |z-q| := by
    rw [← sq_abs,sq]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  rw [norm_mul,Real.norm_eq_abs,hk,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_div,abs_of_nonneg (sq_nonneg (z-p))]
  calc
    _ ≤ d/(z-p)^2 * |f| := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hd (sq_pos_of_ne_zero (sub_ne_zero.mpr hp)) hd')
        (abs_nonneg _)
    _ = _ := by ring

lemma weighted_bound {p q z : ℝ} (hpq : p < q) (hp : z ≠ p) (hq : z ≠ q)
    (f g : ℝ → ℝ) :
    ‖weighted p q f g z‖ ≤ (q-p)*(‖f z/(z-p)^2‖ + ‖g z/(z-q)^2‖) := by
  have hd := (sub_pos.mpr hpq).le
  have hk : |kernel p q z| = (q-p)/(|z-p| * |z-q|) := by
    rw [kernel_eq hp hq,abs_div,abs_of_nonneg hd,abs_mul]
  simp only [weighted,near,nearer hpq]
  split_ifs with h
  · exact (estimate _ hd hp (sq_lt_sq.mp h).le hk).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hd)
  · rw [mul_comm |z-p|] at hk
    exact (estimate _ hd hq (sq_le_sq.mp (le_of_not_gt h)) hk).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hd)

variable {ι : Type} [Fintype ι] {x : ι → ℝ} {u : ι → ℂ} {r : ℝ} {i j : ι}

lemma measurable_logPart (x : ι → ℝ) (u : ι → ℂ) (r : ℝ) (i : ι) :
    Measurable (logPart x u r i) := by
  unfold logPart density pole
  fun_prop

theorem weighted_integrable (hx : Function.Injective x) (hr : 0 ≤ r)
    (hm : IsPhaseMax x r u) (hpq : x i < x j) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    Integrable (weighted (x i) (x j) (logPart x u r i) (logPart x u r j)) := by
  have h₁ := (siteLaw x hx u r hr hm i hi).1
  have h₂ := (siteLaw x hx u r hr hm j hj).1
  refine ((h₁.norm.add h₂.norm).const_mul (x j-x i)).mono'
    (Measurable.aestronglyMeasurable ?_) ?_
  · exact Measurable.mul (show Measurable (kernel (x i) (x j)) by unfold kernel; fun_prop)
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        (measurable_logPart x u r i) (measurable_logPart x u r j))
  · filter_upwards [Phase.ae_off x] with z hz
    exact weighted_bound hpq (hz i) (hz j) (logPart x u r i) (logPart x u r j)

end Argument

end WeightedHilbert.Bearing
