import WeightedHilbert.LogIntegralVertical

/-!
# Horizontal displacement with a common correction

Adding a multiple of the derivative of the reference logarithm makes a
horizontal translation integrable. Its integral vanishes by Fubini.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace WeightedHilbert.LogIntegral

def line (y : ℝ) : ℝ := log (1 + y ^ 2)
def slope (y : ℝ) : ℝ := 2 * y / (1 + y ^ 2)
def profile (y : ℝ) : ℝ := (1 + y ^ 2)⁻¹

lemma hasDerivAt_line (y : ℝ) : HasDerivAt line (slope y) y := by
  have h : 1 + y ^ 2 ≠ 0 := by positivity
  simpa [line, slope] using (((hasDerivAt_id' y).pow 2).const_add 1).log h

lemma continuous_slope : Continuous slope := by
  unfold slope
  exact Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)

lemma slope_difference (x y : ℝ) :
    ‖slope x - slope y‖ ≤ |x - y| * (profile x + profile y) := by
  have hx : 0 < 1 + x ^ 2 := by positivity
  have hy : 0 < 1 + y ^ 2 := by positivity
  have he : slope x - slope y =
      (x - y) * ((2 * (1 - x * y)) / ((1 + x ^ 2) * (1 + y ^ 2))) := by
    unfold slope
    field_simp
    ring
  rw [he, Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_div, abs_of_pos (mul_pos hx hy)]
  unfold profile
  field_simp
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x - y)], by nlinarith [sq_nonneg (x + y)]⟩

lemma line_difference_limit (a : ℝ) {l : Filter ℝ}
    (hi : Tendsto (fun y : ℝ => y⁻¹) l (𝓝 0)) (hne : ∀ᶠ y in l, y ≠ 0) :
    Tendsto (fun y => line y - line (y - a)) l (𝓝 0) := by
  have hc : Tendsto (fun t : ℝ => (t ^ 2 + 1) / (t ^ 2 + (1 - a*t)^2))
      (𝓝 0) (𝓝 1) := by
    have hc' : ContinuousAt (fun t : ℝ => (t ^ 2 + 1) / (t ^ 2 + (1 - a*t)^2)) 0 := by
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    simpa using hc'.tendsto
  have hh := (hc.comp hi).log one_ne_zero
  rw [log_one] at hh
  refine hh.congr' ?_
  filter_upwards [hne] with y hy
  have h₁ : 0 < 1 + y^2 := by positivity
  have h₂ : 0 < 1 + (y - a)^2 := by positivity
  simp only [Function.comp_apply, line, ← log_div h₁.ne' h₂.ne']
  congr 1
  have h₃ : 0 < y⁻¹ ^ 2 + (1 - a*y⁻¹)^2 := by positivity
  field_simp

lemma slope_diff_integrable (a : ℝ) :
    Integrable (fun y => slope y - slope (y - a)) ∧
    (∫ y : ℝ, ‖slope y - slope (y - a)‖) ≤ |a| * (π + π) := by
  have hp : Integrable profile := integrable_inv_one_add_sq
  have hb := (hp.add (hp.comp_sub_right a)).const_mul |a|
  have hineq (y : ℝ) : ‖slope y - slope (y - a)‖ ≤ |a| * (profile y + profile (y - a)) := by
    simpa using slope_difference y (y - a)
  have hi : Integrable (fun y => slope y - slope (y - a)) := by
    refine hb.mono' ?_ (Eventually.of_forall hineq)
    exact (continuous_slope.sub (continuous_slope.comp
      (continuous_id.sub continuous_const))).aestronglyMeasurable
  refine ⟨hi, (integral_mono hi.norm hb hineq).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hp (hp.comp_sub_right a),
    integral_sub_right_eq_self profile a]
  exact congrArg (fun z => |a| * (z + z)) integral_univ_inv_one_add_sq

lemma slope_diff_integral (a : ℝ) :
    (∫ y, slope y - slope (y - a)) = 0 := by
  have hd (y : ℝ) : HasDerivAt (fun y => line y - line (y - a))
      (slope y - slope (y - a)) y := by
    simpa [Function.comp_def] using (hasDerivAt_line y).sub
      ((hasDerivAt_line (y - a)).comp y ((hasDerivAt_id' y).sub_const a))
  simpa using integral_of_hasDerivAt_of_tendsto hd (slope_diff_integrable a).1
    (line_difference_limit a tendsto_inv_atBot_zero (eventually_ne_atBot _))
    (line_difference_limit a tendsto_inv_atTop_zero (eventually_ne_atTop _))

/-- The horizontal part of the reference logarithm with the first-order term removed. -/
def displacement (a y : ℝ) : ℝ := line (y - a) - line y + a * slope y

def shiftDiff (a t y : ℝ) : ℝ := slope y - slope (y - a * t)

lemma shiftDiff_primitive (a y : ℝ) :
    a * (∫ t in Ioc (0 : ℝ) 1, shiftDiff a t y) = displacement a y := by
  have hd (t : ℝ) : HasDerivAt (fun s => line (y - a * s) + s * (a * slope y))
      (a * shiftDiff a t y) t := by
    have h := (hasDerivAt_line (y - a * t)).comp t
      (((hasDerivAt_id' t).const_mul a).const_sub y)
    convert h.add ((hasDerivAt_id' t).mul_const (a * slope y)) using 1
    unfold shiftDiff
    ring
  have hc : Continuous (fun t => a * shiftDiff a t y) :=
    continuous_const.mul (continuous_const.sub
      (continuous_slope.comp (by fun_prop : Continuous (fun t => y - a * t))))
  rw [← integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable 0 1)]
  simp [displacement]
  ring

lemma shiftDiff_integrable (a : ℝ) :
    Integrable (Function.uncurry (shiftDiff a))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
  have hm : Measurable (Function.uncurry (shiftDiff a)) := by
    have hc : Continuous (Function.uncurry (shiftDiff a)) := by
      exact (continuous_slope.comp continuous_snd).sub
        (continuous_slope.comp (by fun_prop : Continuous (fun p : ℝ × ℝ => p.2 - a * p.1)))
    exact hc.measurable
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨Eventually.of_forall
    (fun t => (slope_diff_integrable (a * t)).1), ?_⟩
  have hg : IntegrableOn (fun _ : ℝ => |a| * (π + π)) (Ioc (0 : ℝ) 1) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine hg.mono' (hm.aestronglyMeasurable.norm.integral_prod_right') ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  refine (slope_diff_integrable (a * t)).2.trans ?_
  rw [abs_mul, abs_of_pos ht.1]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg a) ht.2)
    (by positivity)

lemma horizontal (a : ℝ) : Integrable (displacement a) ∧ (∫ y, displacement a y) = 0 := by
  have h := shiftDiff_integrable a
  have he : displacement a = fun y => a * ∫ t in Ioc (0 : ℝ) 1, shiftDiff a t y :=
    funext fun y => (shiftDiff_primitive a y).symm
  rw [he]
  refine ⟨h.integral_prod_right.const_mul _, ?_⟩
  rw [integral_const_mul, ← integral_integral_swap h]
  simp only [shiftDiff, slope_diff_integral, integral_zero, mul_zero]

/-- A single logarithm with the same reference profile and linear correction at infinity. -/
def corrected (z : ℂ) (y : ℝ) : ℝ :=
  log (Complex.normSq ((y : ℂ) - z)) - line y + z.re * slope y

lemma corrected_integral (z : ℂ) :
    Integrable (corrected z) ∧ (∫ y, corrected z y) = 2 * π * (|z.im| - 1) := by
  let V : ℝ → ℝ → ℝ := fun b y => log (y^2 + b^2) - log (y^2)
  have hv (b : ℝ) (hb : 0 ≤ b) : Integrable (V b) ∧ (∫ y, V b y) = 2 * π * b :=
    vertical hb
  have h₀ := hv |z.im| (abs_nonneg _)
  have h₁ := hv 1 zero_le_one
  have h₂ := horizontal z.re
  have he : corrected z = fun y => V |z.im| (y - z.re) - V 1 (y - z.re) +
      displacement z.re y := by
    funext y
    have hn : Complex.normSq ((y : ℂ) - z) = (y - z.re)^2 + z.im^2 := by
      simp [Complex.normSq_apply]
      ring
    simp only [corrected, hn, V, sq_abs, displacement, line, one_pow]
    rw [add_comm 1 ((y - z.re) ^ 2)]
    ring
  rw [he]
  have ha := h₀.1.comp_sub_right z.re
  have hb := h₁.1.comp_sub_right z.re
  have hd : Integrable (fun y => V |z.im| (y - z.re) - V 1 (y - z.re)) := ha.sub hb
  refine ⟨hd.add h₂.1, ?_⟩
  rw [integral_add hd h₂.1, integral_sub ha hb,
    integral_sub_right_eq_self (V |z.im|) z.re, integral_sub_right_eq_self (V 1) z.re,
    h₀.2, h₁.2, h₂.2]
  ring

end WeightedHilbert.LogIntegral
