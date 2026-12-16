import WeightedHilbert.PhaseStationarity
/-!
# Moving a chosen pole to infinity

Section 2. The fractional linear change of variable is kept within the
class of finite normalized Cauchy sums in NormalizedLog.
-/
noncomputable section
open MeasureTheory ComplexConjugate Filter Topology
open scoped BigOperators
namespace WeightedHilbert.Phase
variable {ι : Type} [Fintype ι]

open scoped Classical

/-- The chosen pole becomes the site 0 in the transformed data. -/
def shifted (x : ι → ℝ) (i k : ι) : ℝ := (x i - x k)⁻¹

/-- The residue at 0 encodes the old constant term. -/
def newCoeff (x : ι → ℝ) (u : ι → ℂ) (r : ℝ) (i k : ι) : ℂ :=
  ((if k = i then (r : ℂ) else 0) + Complex.I * (u k / ((x i - x k : ℝ) : ℂ))) / u i

omit [Fintype ι] in
lemma shifted_injective {x : ι → ℝ} (hx : Function.Injective x) (i : ι) :
    Function.Injective (shifted x i) := by
  exact inv_injective.comp (sub_right_injective.comp hx)

lemma sum_newCoeff (x : ι → ℝ) (u : ι → ℂ) (r : ℝ) (i : ι) :
    (∑ k, newCoeff x u r i k) = cauchy x u r (x i) / u i := by
  unfold newCoeff cauchy
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

omit [Fintype ι] in
private lemma transformed_term {x : ι → ℝ} (hx : Function.Injective x) (u : ι → ℂ)
    (i k : ι) {w : ℂ} (hw : w ≠ 0) :
    u k / ((x i - x k : ℝ) : ℂ) / (w - ↑(shifted x i k)) =
      u k / ((x i : ℂ) - w⁻¹ - (x k : ℂ)) / w + (if k = i then u i else 0) := by
  by_cases hk : k = i
  · subst k
    rw [sub_self, Complex.ofReal_zero, div_zero, zero_div, if_pos rfl,
      show (x i : ℂ) - w⁻¹ - x i = -w⁻¹ by ring]
    rw [div_neg, div_inv_eq_mul, neg_div, mul_div_cancel_right₀ _ hw, neg_add_cancel]
  · have hn : (x i : ℂ) - x k ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne (hx.ne (Ne.symm hk)))
    simp only [if_neg hk, add_zero, shifted, Complex.ofReal_inv, Complex.ofReal_sub, div_div]
    congr 1
    rw [mul_sub, mul_inv_cancel₀ hn]
    calc
      _ = ((x i : ℂ) - x k) * w - w⁻¹ * w := by rw [inv_mul_cancel₀ hw]
      _ = _ := by ring

private lemma transformed_sum {x : ι → ℝ} (hx : Function.Injective x) (u : ι → ℂ)
    (r : ℝ) (i : ι) {w : ℂ} (hw : w ≠ 0) :
    (∑ k, newCoeff x u r i k / (w - ↑(shifted x i k))) =
    ((r : ℂ) / w + Complex.I *
      ((∑ k, u k / ((x i : ℂ) - w⁻¹ - x k)) / w + u i)) / u i := by
  calc
    _ = ∑ k, ((if k = i then (r : ℂ) / w else 0) + Complex.I *
        (u k / ((x i - x k : ℝ) : ℂ) / (w - ↑(shifted x i k)))) / u i := by
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold newCoeff
      by_cases hk : k = i
      · subst k
        simp only [shifted, sub_self, inv_zero, Complex.ofReal_zero, sub_zero, if_pos]
        ring
      · simp only [if_neg hk, zero_add]
        ring
    _ = _ := by
      simp_rw [transformed_term hx u i _ hw]
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_add_distrib, ← Finset.sum_div]
      simp

private lemma rational_identity {s a b w : ℂ} (ha : a ≠ 0) (hw : w ≠ 0) :
    1 + Complex.I * ((b / w + Complex.I * (s / w + a)) / a) =
    Complex.I * (b + Complex.I * s) / (w * a) := by
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The Möbius transform, as an identity valid even at the other real sites. -/
lemma transformed_cauchy {x : ι → ℝ} (hx : Function.Injective x) (u : ι → ℂ) (r : ℝ)
    {i : ι} (hi : u i ≠ 0) {w : ℂ} (hw : w ≠ 0) :
    cauchy (shifted x i) (newCoeff x u r i) 1 w =
      Complex.I * cauchy x u r ((x i : ℂ) - w⁻¹) / (w * u i) := by
  unfold cauchy
  rw [Complex.ofReal_one, transformed_sum hx u r i hw]
  exact rational_identity hi hw

lemma transformed_zero_free {x : ι → ℝ} (hx : Function.Injective x) {u : ι → ℂ}
    {r : ℝ} (hm : IsPhaseMax x r u) {i : ι} (hi : u i ≠ 0) (w : ℂ) (hw : 0 < w.im) :
    cauchy (shifted x i) (newCoeff x u r i) 1 w ≠ 0 := by
  have hw' : w ≠ 0 := by
    intro h
    simp [h] at hw
  have hz : 0 < ((x i : ℂ) - w⁻¹).im := by
    rw [Complex.sub_im, Complex.ofReal_im, Complex.inv_im, zero_sub, neg_div, neg_neg]
    exact div_pos hw (Complex.normSq_pos.mpr hw')
  rw [transformed_cauchy hx u r hi hw']
  exact div_ne_zero (mul_ne_zero Complex.I_ne_zero (upper_ne_zero hx hm (.inr ⟨i, hi⟩) hz))
    (mul_ne_zero hw' hi)

def mobius (a y : ℝ) : ℝ := (a - y)⁻¹

lemma transformed_boundary {x : ι → ℝ} (hx : Function.Injective x) {u : ι → ℂ}
    {r : ℝ} (hm : IsPhaseMax x r u) {i : ι} (hi : u i ≠ 0) {y : ℝ} (hy : ∀ k, y ≠ x k) :
    Complex.normSq (cauchy (shifted x i) (newCoeff x u r i) 1 (mobius (x i) y)) =
      (r ^ 2 + density x (mass u) y) / pole x (mass u) i y := by
  have hn : (mobius (x i) y : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (sub_ne_zero.mpr (Ne.symm (hy i))))
  have hm' : (x i : ℂ) - (mobius (x i) y : ℂ)⁻¹ = (y : ℂ) := by
    simp [mobius]
  rw [transformed_cauchy hx u r hi hn, hm', Complex.normSq_div, Complex.normSq_mul,
    Complex.normSq_I, one_mul, boundary hx hm hy, Complex.normSq_mul, Complex.normSq_ofReal]
  unfold pole mobius mass
  congr 1
  rw [← mul_inv, ← sq, ← neg_sub y (x i), neg_sq, div_eq_mul_inv, mul_comm]

lemma normalized_at_site (hlog : NormalizedLog) {x : ι → ℝ} (hx : Function.Injective x)
    {u : ι → ℂ} {r : ℝ} (hm : IsPhaseMax x r u) {i : ι} (hi : u i ≠ 0) :
    Integrable (fun w : ℝ =>
      Real.log (Complex.normSq (cauchy (shifted x i) (newCoeff x u r i) 1 w))) ∧
    (∫ w : ℝ, Real.log (Complex.normSq (cauchy (shifted x i) (newCoeff x u r i) 1 w))) =
      2 * Real.pi * (cauchy x u r (x i) / u i).re := by
  have h := hlog (shifted x i) (newCoeff x u r i) (shifted_injective hx i)
    (by rw [sum_newCoeff]; exact site_real hm i) (transformed_zero_free hx hm hi)
  rwa [sum_newCoeff] at h

end WeightedHilbert.Phase
