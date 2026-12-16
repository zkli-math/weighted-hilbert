import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import WeightedHilbert.Identities

/-!
# Vertical contribution to the rational logarithm formula

We integrate the derivative with respect to the height over the strip between
the real axis and the zero. The scaled Cauchy kernel has integral twice pi.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace WeightedHilbert.LogIntegral

/-- The radial derivative of the logarithm of a squared distance. -/
def vder (s y : ℝ) : ℝ := 2 * s / (y ^ 2 + s ^ 2)

lemma vder_integral {s : ℝ} (hs : 0 < s) :
    Integrable (vder s) ∧ (∫ y, vder s y) = 2 * π := by
  have he : vder s = fun y => (2 / s) * (1 + (y / s) ^ 2)⁻¹ := by
    ext y
    unfold vder
    have h₁ : 0 < y ^ 2 + s ^ 2 := by positivity
    have h₂ : 0 < 1 + (y / s) ^ 2 := by positivity
    field_simp
    ring
  rw [he]
  constructor
  · exact (integrable_inv_one_add_sq.comp_div hs.ne').const_mul _
  · rw [integral_const_mul, Measure.integral_comp_div (fun y : ℝ => (1 + y ^ 2)⁻¹) s,
      integral_univ_inv_one_add_sq, abs_of_pos hs, smul_eq_mul]
    field_simp

lemma vder_primitive {b y : ℝ} (hb : 0 ≤ b) (hy : y ≠ 0) :
    (∫ s in Ioc (0 : ℝ) b, vder s y) = log (y^2 + b^2) - log (y^2) := by
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ => log (y^2 + t^2)) (vder s y) s := by
    have h : y ^ 2 + s ^ 2 ≠ 0 := by positivity
    simpa [vder] using (((hasDerivAt_id' s).pow 2).const_add (y^2)).log h
  have hc : Continuous (fun s => vder s y) := by
    unfold vder
    exact Continuous.div (by fun_prop) (by fun_prop) (fun s => by positivity)
  rw [← intervalIntegral.integral_of_le hb,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
        (hc.intervalIntegrable 0 b)]
  simp

/-- The vertical displacement from zero height is integrable, even at the real root. -/
lemma vertical {b : ℝ} (hb : 0 ≤ b) :
    Integrable (fun y : ℝ => log (y ^ 2 + b ^ 2) - log (y ^ 2)) ∧
      (∫ y : ℝ, log (y ^ 2 + b ^ 2) - log (y ^ 2)) = 2 * π * b := by
  have hs : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) b), 0 < s :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ h => h.1)
  have hi : Integrable (Function.uncurry vder)
      ((volume.restrict (Ioc (0 : ℝ) b)).prod volume) := by
    refine (integrable_prod_iff ?_).mpr ⟨hs.mono (fun _ h => (vder_integral h).1), ?_⟩
    · exact (show Measurable (Function.uncurry vder) by
        unfold Function.uncurry vder
        fun_prop).aestronglyMeasurable
    · have h0 : IntegrableOn (fun _ : ℝ => 2 * π) (Ioc 0 b) :=
        integrableOn_const measure_Ioc_lt_top.ne
      refine h0.congr ?_
      filter_upwards [hs] with s hs
      change 2 * π = ∫ y, ‖vder s y‖
      rw [← (vder_integral hs).2]
      apply integral_congr_ae
      filter_upwards with y
      exact (Real.norm_of_nonneg (by unfold vder; positivity)).symm
  have he : (fun y : ℝ => ∫ s in Ioc (0 : ℝ) b, vder s y) =ᵐ[volume]
      (fun y => log (y ^ 2 + b ^ 2) - log (y ^ 2)) := by
    filter_upwards [show ∀ᵐ y : ℝ, y ≠ 0 by simp [ae_iff, measure_singleton]] with y hy
    exact vder_primitive hb hy
  refine ⟨hi.integral_prod_right.congr he, ?_⟩
  rw [← integral_congr_ae he, ← integral_integral_swap hi]
  have he' : (fun s => ∫ y : ℝ, vder s y) =ᵐ[volume.restrict (Ioc (0 : ℝ) b)]
      (fun _ => 2 * π) := hs.mono fun _ h => (vder_integral h).2
  rw [integral_congr_ae he', setIntegral_const, volume_real_Ioc, sub_zero,
      max_eq_left hb, smul_eq_mul, mul_comm]

end WeightedHilbert.LogIntegral
