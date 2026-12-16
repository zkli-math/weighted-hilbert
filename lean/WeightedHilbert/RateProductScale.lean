import Mathlib.Analysis.Calculus.Deriv.Inv
import WeightedHilbert.RateProductFourth

/-!
# The fourth-order estimate at a site of another copy

Expansion in the real parameter q = r/(z-t) gives a uniform bound for
the logarithmic derivative and for its comparison with the interval integral.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators
namespace WeightedHilbert.Rate.Product

variable {ι : Type} {n k : ℕ}
variable {a μ C ε : ℝ} {v : Fin n → ℂ} {t r : ι → ℝ}

variable {A : ι} {x : ℝ}

lemma factor_derivative (t r : ι → ℝ) (v : Fin n → ℂ) (A : ι) {z : ℂ}
    (hz : ∀ j, z ≠ (sites t r n (A,j):ℂ)) :
    HasDerivAt (factor t r v A) (-Complex.I * second t r v A z) z := by
  have hd (j : Fin n) : HasDerivAt
      (fun w : ℂ => ((r A:ℂ) * v j) / (w - sites t r n (A,j)))
      (-(((r A:ℂ)*v j) / (z - sites t r n (A,j))^2)) z := by
    have hh := (hasDerivAt_const z ((r A:ℂ)*v j)).fun_div
        ((hasDerivAt_id' z).sub_const (sites t r n (A,j):ℂ)) (sub_ne_zero.mpr (hz j))
    simpa only [zero_mul, zero_sub, mul_one, neg_div] using hh
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hd j)
  have hh := (hs.const_mul Complex.I).const_add 1
  rw [Finset.sum_neg_distrib, mul_neg, ← neg_mul] at hh
  exact hh

lemma normalized_distance (ht : x - t A ≠ 0) (j : Fin n) :
    (x:ℂ) - sites t r n (A,j) =
      ((x-t A:ℝ):ℂ) * ((1-r A/(x-t A)*mid n j:ℝ):ℂ) := by
  rw [← Complex.ofReal_sub, ← Complex.ofReal_mul]
  congr 1
  rw [mul_sub, mul_one, ← mul_assoc, mul_div_cancel₀ _ ht, sites]
  ring

lemma factor_normalized (v : Fin n → ℂ) (ht : x-t A ≠ 0) :
    factor t r v A x = normalized v (r A/(x-t A)) := by
  rw [factor, normalized, simple, mul_assoc]
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [normalized_distance ht j, Complex.ofReal_div, div_mul_div_comm]

lemma second_normalized (v : Fin n → ℂ) (ht : x-t A ≠ 0) :
    second t r v A x = ((r A/(x-t A)^2:ℝ):ℂ) * double v (r A/(x-t A)) := by
  rw [second,double,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [normalized_distance ht j, mul_pow, Complex.ofReal_div, Complex.ofReal_pow, div_mul_div_comm]

lemma interval_normalized (a : ℝ) (n : ℕ) (ht : x-t A ≠ 0) :
    a * charge t r n A x = (r A/(x-t A)^2) *
      (lead n a / (1-((r A/(x-t A))*(((n:ℝ)+1)/2))^2)) := by
  rw [charge, len, ← mul_div_assoc, div_mul_div_comm, mul_sub, mul_one,
    ← mul_pow, ← mul_assoc (x-t A), mul_div_cancel₀ _ ht, lead]
  congr 1 <;> ring

lemma ratio_small (hr : 0 < r A) (h : 900 * r A ≤ |x-t A|) :
    |r A/(x-t A)| ≤ 1/900 := by
  rw [abs_div, abs_of_pos hr, div_le_iff₀ (by linarith : 0 < |x-t A|)]
  linarith

lemma scaled_error {b u q d : ℝ} (hb : 0 < b) (e : |u - q| ≤ 20000000 * (b/d)^2) :
    |b/d^2*u - b/d^2*q| ≤ 20000000 * b^3 / d^4 := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (div_nonneg hb.le (sq_nonneg _))]
  exact (mul_le_mul_of_nonneg_left e (div_nonneg hb.le (sq_nonneg _))).trans_eq (by ring)

/-- Both real-part approximations in (fourthexp), after scaling by the radius. -/
theorem fourth (hv : ProductData a μ v) (hr : 0 < r A) (h : 900 * r A ≤ |x-t A|) :
    |(second t r v A x / factor t r v A x).re -
        (r A/(x-t A)^2) * lead n a| ≤ 20000000 * (r A)^3 / (x-t A)^4 ∧
    |(second t r v A x / factor t r v A x).re -
        a * charge t r n A x| ≤ 20000000 * (r A)^3 / (x-t A)^4 := by
  have ht : x-t A ≠ 0 := abs_pos.mp (by linarith)
  have hq := ratio_small hr h
  rw [second_normalized _ ht, factor_normalized _ ht, mul_div_assoc,
    Complex.re_ofReal_mul,interval_normalized _ _ ht]
  constructor
  · exact scaled_error hr ((quotient_error hv hq).trans (by linarith [sq_nonneg (r A/(x-t A))]))
  · exact scaled_error hr (normalized_fourth hv hq)

theorem logarithmic_fourth (hv : ProductData a μ v) (hr : 0 < r A)
    (h : 900 * r A ≤ |x-t A|) :
    let L := (Complex.I * deriv (factor t r v A) x / factor t r v A x).re
    |L - (r A/(x-t A)^2) * lead n a| ≤ 20000000 * (r A)^3 / (x-t A)^4 ∧
    |L - a * charge t r n A x| ≤ 20000000 * (r A)^3 / (x-t A)^4 := by
  have hz (j : Fin n) : (x:ℂ) ≠ sites t r n (A,j) := by
    intro he
    have he' := Complex.ofReal_injective he
    have hh : |x-t A| ≤ 22 * r A := by
      rw [he',sites,add_sub_cancel_left,abs_mul,abs_of_pos hr,mul_comm]
      exact mul_le_mul_of_nonneg_right (small_mid hv.size j) hr.le
    linarith
  simp only [(factor_derivative t r v A hz).deriv, ← mul_assoc, mul_neg,
    Complex.I_mul_I, neg_neg, one_mul]
  exact fourth hv hr h

lemma scaled_dist {D b z : ℝ} (hD : 0 < D) (hb : 0 < b)
    (hz : 9/10 * D ≤ |z|) :
    20000000 * b^3 / z^4 ≤ 1000000000 * b^3 / D^4 := by
  have hp : 0 < |z| := by linarith
  have h4 : D^4 ≤ 16 * z^4 := by
    have h := pow_le_pow_left₀ hD.le (by linarith : D ≤ 2*|z|) 4
    rw [mul_pow,(by decide : Even 4).pow_abs] at h
    norm_num at h
    exact h
  have hz' := abs_pos.mp hp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ b^3),
    show 0 ≤ b^3 * z^4 by positivity]

theorem site_fourth (hp : Spacing t r) (hv : ProductData a μ v)
    {i : ι × Fin n} (ha : A ≠ i.1) :
    |(second t r v A (sites t r n i) / factor t r v A (sites t r n i)).re -
      a * charge t r n A (sites t r n i)| ≤
      1000000000 * (r A)^3 / |t i.1 - t A|^4 := by
  have hh := off_center hp hv.size ha
  have hr := radius_pos hp A
  have h : 900*r A ≤ |sites t r n i - t A| := by linarith [sep_right hp ha]
  exact (fourth hv hr h).2.trans (scaled_dist (dist_pos hp ha) hr hh)

end WeightedHilbert.Rate.Product
