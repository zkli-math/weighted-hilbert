import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import WeightedHilbert.Bearing

/-!
# An angular integral for one reflected pair

Vary the direction of a point of modulus r. The angular derivative of
−log(radial r t w)/w is a translated Poisson kernel. The resulting
integral also covers the two directions with zero imaginary part.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators Classical
namespace WeightedHilbert.Bearing

namespace Argument
open Real LogIntegral

def radial (r t w : ℝ) : ℝ := (w-r*sin t)^2 + (r*cos t)^2

def arcKernel (r t w : ℝ) : ℝ := vder (r*cos t) (w-r*sin t)

def spread (r a b w : ℝ) : ℝ := (log (radial r a w) - log (radial r b w)) / w

lemma radial_eq (r t w : ℝ) : radial r t w = w^2 + r^2 - 2*w*r * sin t := by
  unfold radial
  linear_combination r^2 * (sin_sq_add_cos_sq t)

lemma radial_pos {r w : ℝ} (hr : 0 < r) (hw : w ≠ r) (hw' : w ≠ -r) (t : ℝ) :
    0 < radial r t w := by
  rw [radial_eq]
  rcases le_total 0 w with h|h
  · have h₁ : 0 < (w-r)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hw)
    have h₂ := mul_le_mul_of_nonneg_left (sin_le_one t) (by positivity : 0 ≤ 2*w*r)
    linarith
  · have h₁ : 0 < (w+r)^2 := sq_pos_of_ne_zero (by rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr hw')
    have h₂ := mul_le_mul_of_nonpos_left (neg_one_le_sin t)
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 2) h) hr.le)
    linarith

lemma arc_line {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (-(π/2)) (π/2)) :
    Integrable (arcKernel r t) ∧ (∫ w, arcKernel r t w) = 2*π := by
  obtain ⟨hi,he⟩ := vder_integral (mul_pos hr (cos_pos_of_mem_Ioo ht))
  exact ⟨hi.comp_sub_right (r*sin t),
    (integral_sub_right_eq_self _ (r*sin t)).trans he⟩

lemma spread_primitive {r w a b : ℝ} (hr : 0 < r) (hab : a ≤ b)
    (h0 : w ≠ 0) (hw : w ≠ r) (hw' : w ≠ -r) :
    (∫ t in Ioo a b, arcKernel r t w) = spread r a b w := by
  have hp := radial_pos hr hw hw'
  have hd (t : ℝ) : HasDerivAt (fun s => -log (radial r s w) / w) (arcKernel r t w) t := by
    have h : HasDerivAt (fun s => radial r s w) (-(2*w*r*cos t)) t := by
      simp_rw [radial_eq]
      exact ((hasDerivAt_sin t).const_mul (2*w*r)).const_sub (w^2+r^2)
    convert ((h.log (hp t).ne').neg.div_const w) using 1
    change 2*(r*cos t) / radial r t w = _
    field_simp
  have hc : Continuous (fun t => arcKernel r t w) := by
    change Continuous (fun t => 2*(r*cos t) / radial r t w)
    exact Continuous.div (by fun_prop) (by unfold radial; fun_prop) (fun t => (hp t).ne')
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable _ _),spread]
  ring

lemma spread_increasing {r a b : ℝ} (hr : 0 < r)
    (ha : -(π/2) ≤ a) (hb : b ≤ π/2) (hab : a ≤ b) :
    Integrable (spread r a b) ∧ (∫ w, spread r a b w) = 2*π*(b-a) := by
  have hs : ∀ᵐ t ∂volume.restrict (Ioo a b), t ∈ Ioo (-(π/2)) (π/2) :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun _ ht => Ioo_subset_Ioo ha hb ht)
  have hi : Integrable (Function.uncurry (arcKernel r))
      ((volume.restrict (Ioo a b)).prod volume) := by
    refine (integrable_prod_iff ?_).mpr ⟨hs.mono (fun _ h => (arc_line hr h).1), ?_⟩
    · exact (show Measurable (Function.uncurry (arcKernel r)) by
        unfold Function.uncurry arcKernel vder
        fun_prop).aestronglyMeasurable
    · have ht : IntegrableOn (fun _ : ℝ => 2*π) (Ioo a b) :=
        integrableOn_const (by simp [Real.volume_Ioo])
      refine ht.congr ?_
      filter_upwards [hs] with t ht
      change 2*π = ∫ w, ‖arcKernel r t w‖
      rw [← (arc_line hr ht).2]
      apply integral_congr_ae
      filter_upwards with w
      have hp := cos_pos_of_mem_Ioo ht
      exact (Real.norm_of_nonneg (by unfold arcKernel vder; positivity)).symm
  have he : (fun w => ∫ t in Ioo a b, arcKernel r t w) =ᵐ[volume] spread r a b := by
    have h (c : ℝ) : ∀ᵐ w : ℝ, w ≠ c := by simp [ae_iff]
    filter_upwards [h 0,h r,h (-r)] with w h0 hw hw'
    exact spread_primitive hr hab h0 hw hw'
  refine ⟨hi.integral_prod_right.congr he, ?_⟩
  rw [← integral_congr_ae he, ← integral_integral_swap hi]
  have ht : (fun t => ∫ w, arcKernel r t w) =ᵐ[volume.restrict (Ioo a b)]
      (fun _ => 2*π) := hs.mono (fun _ h => (arc_line hr h).2)
  rw [integral_congr_ae ht,setIntegral_const,volume_real_Ioo,max_eq_left (sub_nonneg.mpr hab),
    smul_eq_mul,mul_comm]

theorem spread_integral {r a b : ℝ} (hr : 0 < r) (ha : a ∈ Icc (-(π/2)) (π/2))
    (hb : b ∈ Icc (-(π/2)) (π/2)) :
    Integrable (spread r a b) ∧ (∫ w, spread r a b w) = 2*π*(b-a) := by
  rcases le_total a b with h|h
  · exact spread_increasing hr ha.1 hb.2 h
  obtain ⟨hi,he⟩ := spread_increasing hr hb.1 ha.2 h
  have hf : spread r a b = fun w => -spread r b a w := by
    funext w
    unfold spread
    ring
  rw [hf,integral_neg,he]
  exact ⟨hi.neg,by ring⟩

end Argument

end WeightedHilbert.Bearing
