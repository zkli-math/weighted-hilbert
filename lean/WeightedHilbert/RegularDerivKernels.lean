import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import WeightedHilbert.RegularExact

/-!
# The two rational kernels on a regular string

Appendix C.3. The derivative kernel is signed on the forward ray.
Uniform bounds on the backward ray use its moving endpoint at z = -1/2.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators
namespace WeightedHilbert.RegularGrid

open Stopping Regular

def fKer (z : ℝ) : ℝ := 1 / (1+z)^2

def gKer (z : ℝ) : ℝ := (1-z) / (1+z)^3

@[fun_prop] lemma fKer_meas : Measurable fKer := by unfold fKer; fun_prop
@[fun_prop] lemma gKer_meas : Measurable gKer := by unfold gKer; fun_prop

lemma fKer_nonneg (z : ℝ) : 0 ≤ fKer z := div_nonneg zero_le_one (sq_nonneg _)

lemma fKer_forward {z : ℝ} (hz : 0 ≤ z) : |fKer z| ≤ 1 := by
  rw [abs_of_nonneg (fKer_nonneg _), fKer]
  exact div_le_self zero_le_one (by nlinarith [sq_nonneg z])

lemma fKer_backward {z : ℝ} (hz : -(1/2) ≤ z) : |fKer z| ≤ 4 := by
  rw [abs_of_nonneg (fKer_nonneg _), fKer, div_le_iff₀ (by
    exact sq_pos_of_pos (by linarith))]
  nlinarith [sq_nonneg (1 / 2 + z)]

lemma gKer_forward {z : ℝ} (hz : 0 ≤ z) : |gKer z| ≤ 1 := by
  rw [gKer, abs_div, abs_of_pos (by positivity : 0 < (1+z)^3)]
  apply div_le_one_of_le₀ _ (by positivity)
  have h : |1-z| ≤ 1+z := abs_le.mpr ⟨by linarith, by linarith⟩
  exact h.trans (le_self_pow₀ (by linarith) (by decide))

lemma gKer_backward {z : ℝ} (hz : -(1/2) ≤ z) (hz' : z ≤ 0) : |gKer z| ≤ 12 := by
  have hh : 0 < 1 + z := by linarith
  rw [gKer, abs_div, abs_of_pos (by linarith : 0 < 1-z),
    abs_of_pos (by positivity : 0 < (1+z)^3), div_le_iff₀ (by positivity)]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (by linarith : (1:ℝ)/2 ≤ 1+z) 3
  linarith

lemma scaled_deriv (c : ℝ) {y : ℝ} (h : 1 + y*c ≠ 0) :
    HasDerivAt (fun t => t * fKer (t*c)) (gKer (y*c)) y := by
  have hy := hasDerivAt_id' y
  have hd := hy.div (((hy.mul_const c).const_add 1).pow 2) (pow_ne_zero 2 h)
  simp only [Pi.pow_apply, Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one] at hd
  simp only [fKer, mul_one_div, gKer]
  convert hd using 1
  field_simp
  ring

lemma forward_D {K : ℝ → ℝ} (hK : Measurable K) (hi : IntegrableOn K (Ioi 0))
    {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun v => K v * gKer (y*v)) (Ioi 0) ∧
    HasDerivAt (fun t => t * forward K t) (∫ v in Ioi (0 : ℝ), K v * gKer (y*v)) y := by
  let G := fun t v => K v * (t * fKer (t*v))
  let G' := fun t v => K v * gKer (t*v)
  have hpos {t : ℝ} (ht : t ∈ Metric.ball y y) : 0 < t := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    linarith [ht.1]
  have hint : IntegrableOn (G y) (Ioi 0) := by
    have he : G y = fun v => y * (K v / (1+y*v)^2) := by
      funext v
      simp only [G, fKer]
      ring
    rw [he]
    exact (forward_int hi hy.le).const_mul _
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (x₀ := y) (μ := volume.restrict (Ioi (0:ℝ))) (F := G) (F' := G')
    (bound := fun v => ‖K v‖) hy
    (Eventually.of_forall (fun t => Measurable.aestronglyMeasurable (by unfold G; fun_prop)))
    hint (Measurable.aestronglyMeasurable (by unfold G'; fun_prop)) (by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv t ht => ?_
      rw [show G' t v = K v * gKer (t*v) from rfl, norm_mul, Real.norm_eq_abs (gKer _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (gKer_forward (mul_pos (hpos ht) hv).le))
    (Integrable.norm hi) (by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv t ht => ?_
      exact (scaled_deriv v (ne_of_gt (add_pos zero_lt_one (mul_pos (hpos ht) hv)))).const_mul _)
  refine ⟨hd.1, hd.2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)⟩
  change t * forward K t = ∫ v in Ioi (0 : ℝ), G t v
  rw [forward, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun v => by simp only [G, fKer]; ring)

end WeightedHilbert.RegularGrid
