import WeightedHilbert.ExteriorLog
import WeightedHilbert.Foundation
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Moving a point off the poles to infinity

Both signs of the displacement are paired before integration, so the
principal values in Appendix C.2 are ordinary Lebesgue integrals here.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace WeightedHilbert.Exterior

variable {ι : Type} [Fintype ι]

def locations (x : ι → ℝ) (a : ℝ) (i : ι) : ℝ := (a - x i)⁻¹

def coeffs (x : ι → ℝ) (u : ι → ℂ) (a : ℝ) (i : ι) : ℂ :=
  u i / ((a : ℂ) - x i)^2 / cauchy x u 1 a

/-- The real part of i F'(a) / F(a) with the derivative taken explicitly. -/
def speed (x : ι → ℝ) (u : ι → ℂ) (a : ℝ) : ℝ :=
  ((∑ i, u i / ((a : ℂ) - x i)^2) / cauchy x u 1 a).re

def paired (f : ℝ → ℝ) (a r : ℝ) : ℝ :=
  (Real.log (f (a+r) / f a) + Real.log (f (a-r) / f a)) / r^2

private lemma fraction {d w : ℂ} (hd : d ≠ 0) (hw : w ≠ 0) (he : w ≠ d⁻¹) (v : ℂ) :
    v / d ^ 2 / (w - d⁻¹) = v / (d - w⁻¹) - v / d := by
  have ht : d - w⁻¹ ≠ 0 := sub_ne_zero.mpr fun h => he (by rw [h, inv_inv])
  have ht' : w - d⁻¹ ≠ 0 := sub_ne_zero.mpr he
  have hm : w * d - 1 ≠ 0 := sub_ne_zero.mpr (fun h => he (by rw [← one_div, eq_div_iff hd]; exact h))
  have hdm : d * w - 1 ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

lemma transform {x : ι → ℝ} {u : ι → ℂ} {a : ℝ} (ha : ∀ i, a ≠ x i)
    (hn : cauchy x u 1 a ≠ 0) {w : ℂ} (hw : w ≠ 0)
    (he : ∀ i, w ≠ locations x a i) :
    cauchy (locations x a) (coeffs x u a) 1 w =
    cauchy x u 1 ((a : ℂ) - w⁻¹) / cauchy x u 1 a := by
  have hh (i : ι) : coeffs x u a i / (w - locations x a i) =
      (u i / ((a : ℂ) - w⁻¹ - x i) - u i / ((a : ℂ) - x i)) / cauchy x u 1 a := by
    have hne : (a : ℂ) - x i ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (ha i))
    have hi := he i
    simp only [locations, Complex.ofReal_inv, Complex.ofReal_sub] at hi ⊢
    rw [coeffs, div_right_comm, fraction hne hw hi, sub_right_comm]
  rw [cauchy, Complex.ofReal_one]
  simp_rw [hh]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← mul_div_assoc]
  apply (eq_div_iff hn).mpr
  rw [add_mul, one_mul, div_mul_cancel₀ _ hn]
  simp only [cauchy, Complex.ofReal_one]
  ring

lemma combine {h : ℝ → ℝ} (hh : Integrable h) (a : ℝ) :
    IntegrableOn (fun r => h (a+r) + h (a-r)) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), h (a+r) + h (a-r)) = ∫ r, h r := by
  have hk := hh.comp_add_left a
  refine ⟨(hk.add (hh.comp_sub_left a)).integrableOn, ?_⟩
  rw [integral_add hk.integrableOn (hh.comp_sub_left a).integrableOn]
  have hn := integral_comp_neg_Ioi 0 (fun r => h (a+r))
  simp only [neg_zero, ← sub_eq_add_neg] at hn
  rw [hn]
  have hc := integral_add_compl measurableSet_Ioi (show Integrable (fun r => h (a+r)) from hk)
    (s := Ioi (0 : ℝ))
  rw [compl_Ioi, integral_add_left_eq_self (μ := volume) h a] at hc
  exact hc

private lemma adjusted_off {x : ι → ℝ} {u : ι → ℂ} {a : ℝ} (hx : Function.Injective x)
    (hm : IsPhaseMax x 1 u) (ha : ∀ i, a ≠ x i) (hn : cauchy x u 1 a ≠ 0)
    {y : ℝ} (hy : ∀ i, y ≠ x i) (hy' : y ≠ a) :
    adjusted (locations x a) (coeffs x u a) (Phase.mobius a y) =
      Real.log ((1 + density x (mass u) y) / (1 + density x (mass u) a)) +
      (∑ i, coeffs x u a i).im * LogIntegral.slope (Phase.mobius a y) := by
  have hw : (Phase.mobius a y : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (sub_ne_zero.mpr (Ne.symm hy')))
  have he (i : ι) : (Phase.mobius a y : ℂ) ≠ locations x a i :=
    Complex.ofReal_injective.ne (inv_injective.ne (sub_right_injective.ne (hy i)))
  have hid : (a : ℂ) - (Phase.mobius a y : ℂ)⁻¹ = (y : ℂ) := by
    simp [Phase.mobius]
  rw [adjusted, transform ha hn hw he, hid, Complex.normSq_div, Phase.boundary hx hm hy,
    Phase.boundary hx hm ha, one_pow]

/-- The numerator in the split passing cost has this integral. -/
theorem derivative_integral {x : ι → ℝ} {u : ι → ℂ} {a : ℝ} (hx : Function.Injective x)
    (hm : IsPhaseMax x 1 u) (ha : ∀ i, a ≠ x i) :
    IntegrableOn (paired (fun z => 1 + density x (mass u) z) a) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), paired (fun z => 1 + density x (mass u) z) a r) =
      2 * Real.pi * speed x u a := by
  have hn : cauchy x u 1 a ≠ 0 := by
    apply Complex.normSq_pos.mp
    rw [Phase.boundary hx hm ha, one_pow]
    exact add_pos_of_pos_of_nonneg zero_lt_one (density_nonneg x (fun i =>
      Complex.normSq_nonneg _) a)
  have hz (w : ℂ) (hw : 0 < w.im) : cauchy (locations x a) (coeffs x u a) 1 w ≠ 0 := by
    have hw' : w ≠ 0 := by intro h; simp [h] at hw
    have he (i : ι) : w ≠ locations x a i :=
      fun h => (hw.ne' ((congrArg Complex.im h).trans (Complex.ofReal_im _)))
    have hp : 0 < ((a : ℂ) - w⁻¹).im := by
      rw [Complex.sub_im, Complex.ofReal_im, Complex.inv_im, zero_sub, neg_div, neg_neg]
      exact div_pos hw (Complex.normSq_pos.mpr hw')
    rw [transform ha hn hw' he]
    exact div_ne_zero (Phase.upper_ne_zero hx hm (Or.inl one_ne_zero) hp) hn
  obtain ⟨hi, he⟩ := adjusted_log _ _ hz
  obtain ⟨hmob, hval⟩ := Phase.mobius_integral a hi
  obtain ⟨hint, hv⟩ := combine hmob a
  let h := fun y => adjusted (locations x a) (coeffs x u a) (Phase.mobius a y) / (y - a)^2
  have hf : (fun r => h (a+r) + h (a-r)) =ᵐ[volume.restrict (Ioi 0)]
      paired (fun z => 1 + density x (mass u) z) a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (Phase.ae_off (fun i => x i - a)),
      ae_restrict_of_ae (Phase.ae_off (fun i => a - x i))] with r hr hp hq
    have h' : 0 < r := hr
    have hp' (i : ι) : a+r ≠ x i := fun h => hp i (by linarith)
    have hq' (i : ι) : a-r ≠ x i := fun h => hq i (by linarith)
    dsimp only [h, paired]
    rw [adjusted_off hx hm ha hn hp' (by linarith), adjusted_off hx hm ha hn hq' (by linarith)]
    simp only [Phase.mobius, LogIntegral.slope, sub_add_cancel_left, sub_sub_cancel,
      add_sub_cancel_left, sub_right_comm a r a, sub_self, zero_sub, inv_neg, neg_sq]
    ring
  refine ⟨hint.congr hf, ?_⟩
  rw [← integral_congr_ae hf, show (∫ r in Ioi (0 : ℝ), h (a+r) + h (a-r)) = _ from hv,
    hval, he]
  simp only [speed, coeffs, Finset.sum_div]

end WeightedHilbert.Exterior

