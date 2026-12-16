import WeightedHilbert.Foundation
import WeightedHilbert.PhaseVariation
/-!
# Real regular parts at a maximum

Section 2. Direct one-coordinate variations give the reality conditions
without asymptotic expansion at any pole.
-/
noncomputable section
open MeasureTheory ComplexConjugate Filter Topology
open scoped BigOperators
namespace WeightedHilbert.Phase
variable {ι : Type} [Fintype ι]

private def mixed (x : ι → ℝ) (u v : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, Complex.I * conj (u i) * v j / ((x i - x j : ℝ) : ℂ)

private lemma mixed_adjoint (x : ι → ℝ) (u v : ι → ℂ) :
    conj (mixed x u v) = mixed x v u := by
  unfold mixed
  simp only [map_sum, map_div₀, map_mul, Complex.conj_I, starRingEnd_self_apply,
    Complex.conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← neg_sub (x i) (x j), Complex.ofReal_neg, div_neg, ← neg_div]
  ring

private lemma H_add (x : ι → ℝ) (u v : ι → ℂ) :
    H x (u + v) = H x u + H x v + 2 * (mixed x v u).re := by
  have h : cForm x (u + v) =
      cForm x u + cForm x v + (mixed x u v + mixed x v u) := by
    unfold cForm mixed
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, map_add]
    ring
  unfold H
  rw [h, ← mixed_adjoint x v u]
  simp only [Complex.add_re, Complex.conj_re]
  ring

lemma sum_regular (x : ι → ℝ) (u : ι → ℂ) (r : ℝ) :
    (∑ i, conj (u i) * cauchy x u r (x i)) =
      (H x u : ℂ) + (r : ℂ) * conj (∑ i, u i) := by
  rw [cForm_real]
  unfold cForm cauchy
  rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, mul_comm (conj (u i)), add_comm]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_sub]
  ring

private lemma impulse [DecidableEq ι] (x : ι → ℝ) (u : ι → ℂ) (r : ℝ) (i : ι) (d : ℂ) :
    phase x r (u + (fun k => if k = i then d else 0)) =
      phase x r u + 2 * (conj d * cauchy x u r (x i)).re := by
  let v : ι → ℂ := fun k => if k = i then d else 0
  have hm (w : ι → ℂ) : mixed x v w =
      ∑ j, Complex.I * conj d * w j / ((x i - x j : ℝ) : ℂ) := by
    unfold mixed
    rw [Finset.sum_eq_single i]
    · simp [v]
    · intro k _ h
      simp [v, h]
    · simp
  have hv : H x v = 0 := by
    change (mixed x v v).re = 0
    rw [hm]
    have h : ∀ j, Complex.I * conj d * v j / ((x i - x j : ℝ) : ℂ) = 0 := by
      intro j
      by_cases hj : j = i <;> simp [v, hj]
    rw [Finset.sum_eq_zero (fun j _ => h j), Complex.zero_re]
  have hu : conj d * cauchy x u r (x i) = conj d * r + mixed x v u := by
    unfold cauchy
    rw [mul_add, hm, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_sub]
    ring
  have hs : (∑ k, v k) = d := by simp [v]
  change phase x r (u + v) = _
  unfold phase
  rw [H_add, hv, hu]
  simp only [Pi.add_apply, Finset.sum_add_distrib, hs, Complex.add_re, Complex.mul_re,
    Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma align (z : ℂ) (h : ∀ a : ℂ, ‖a‖ = 1 → (conj a * z).re ≤ z.re) :
    z.im = 0 := by
  by_cases hz : z = 0
  · simp [hz]
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have ha : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hn]
  have hh := h _ ha
  rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul'] at hh
  have hn' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  rw [sq, mul_div_cancel_right₀ _ hn', Complex.ofReal_re] at hh
  have he : ‖z‖ = z.re := hh.antisymm (Complex.re_le_norm z)
  have hsq := Complex.sq_norm z
  rw [he, Complex.normSq_apply] at hsq
  nlinarith [sq_nonneg z.im]

/-- The regular part, paired with the coefficient, is real even for a zero mass. -/
lemma regular_real {x : ι → ℝ} {u : ι → ℂ} {r : ℝ} (hm : IsPhaseMax x r u) (i : ι) :
    (conj (u i) * cauchy x u r (x i)).im = 0 := by
  classical
  apply align
  intro a ha
  let d := a * u i - u i
  let v := u + (fun k => if k = i then d else 0)
  have hv : mass v = mass u := by
    funext k
    by_cases e : k = i
    · subst k
      have he : v i = a * u i := by simp [v, d]
      unfold mass
      rw [he, Complex.normSq_mul, Complex.normSq_eq_norm_sq a, ha]
      ring
    · simp [mass, v, e]
  have ht := hm v hv
  change phase x r (u + _) ≤ _ at ht
  rw [impulse] at ht
  have hd : conj d * cauchy x u r (x i) =
      conj a * (conj (u i) * cauchy x u r (x i)) - conj (u i) * cauchy x u r (x i) := by
    simp only [d, map_sub, map_mul]
    ring
  rw [hd, Complex.sub_re] at ht
  linarith

lemma normSq_mul_div (z w : ℂ) : (Complex.normSq z : ℂ) * (w / z) = conj z * w := by
  by_cases e : z = 0
  · simp [e]
  rw [Complex.normSq_eq_conj_mul_self, mul_assoc, mul_div_cancel₀ _ e]

/-- The real coefficient of the normalized rational sum at a site. -/
theorem site_real {x : ι → ℝ} {u : ι → ℂ} {r : ℝ} (hm : IsPhaseMax x r u) (i : ι) :
    (cauchy x u r (x i) / u i).im = 0 := by
  by_cases e : u i = 0
  · simp [e]
  have h := regular_real hm i
  rw [← normSq_mul_div, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (Complex.normSq_pos.mpr e).ne'

/-- At positive background the sum of the coefficients is real. -/
theorem sum_real {x : ι → ℝ} {u : ι → ℂ} {r : ℝ} (hm : IsPhaseMax x r u) (hr : r ≠ 0) :
    (∑ i, u i).im = 0 := by
  have h := congrArg Complex.im (sum_regular x u r)
  rw [Complex.im_sum, Finset.sum_eq_zero (fun i _ => regular_real hm i)] at h
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.conj_im, zero_mul, add_zero, zero_add] at h
  exact neg_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hr)

lemma sum_weighted_regular (x : ι → ℝ) (u : ι → ℂ) (r : ℝ) :
    (∑ i, mass u i * (cauchy x u r (x i) / u i).re) =
      H x u + r * (∑ i, u i).re := by
  have h := congrArg Complex.re (sum_regular x u r)
  simp only [← normSq_mul_div, Complex.re_sum, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re] at h
  rw [Complex.re_sum]
  exact h

/-- The first-order term in a finite change of coefficients, with exact quadratic remainder. -/
theorem phase_add (x : ι → ℝ) (r : ℝ) (u v : ι → ℂ) :
    phase x r (u + v) = phase x r u + H x v +
      2 * (∑ i, conj (v i) * cauchy x u r (x i)).re := by
  have hm : (∑ i, conj (v i) * cauchy x u r (x i)) =
      (r : ℂ) * conj (∑ i, v i) + mixed x v u := by
    unfold cauchy mixed
    rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, mul_comm (conj (v i))]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_sub]
    ring
  unfold phase
  rw [H_add, hm]
  simp only [Pi.add_apply, Finset.sum_add_distrib, Complex.add_re, Complex.mul_re,
    Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

end WeightedHilbert.Phase
