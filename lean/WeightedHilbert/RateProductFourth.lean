import WeightedHilbert.RateProductExpansion

/-!
# Cancellation of the cubic term

The coefficient of q in the quotient of the two normalized expressions
has real part zero. The remaining relative error is quadratic in q.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators
namespace WeightedHilbert.Rate.Product

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n k : ℕ}
variable {a μ C ε : ℝ} {v : Fin n → ℂ} {t r : ι → ℝ}

variable {q : ℝ}

def cubic (v : Fin n → ℂ) (a : ℝ) : ℂ :=
  2 * linear v - Complex.I * (lead n a:ℂ)^2

def normalized (v : Fin n → ℂ) (q : ℝ) : ℂ :=
  1 + Complex.I * (q:ℂ) * simple v q

lemma cubic_zero (hv : ProductData a μ v) : (cubic v a).re = 0 := by
  simp [cubic,← Complex.ofReal_pow,Complex.mul_re,linear_zero hv]

lemma cubic_bound (hv : ProductData a μ v) : ‖cubic v a‖ ≤ 23000 := by
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, norm_pow,
    Complex.norm_real, Real.norm_eq_abs]
  linarith [linear_bound hv, pow_le_pow_left₀ (abs_nonneg _) (lead_bound hv) 2]

lemma normalized_lower (hv : ProductData a μ v) (hq : |q| ≤ 1/900) :
    1/2 ≤ ‖normalized v q‖ := by
  have hh := norm_le_norm_add_norm_sub (normalized v q) (1:ℂ)
  rw [norm_one, normalized, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,one_mul] at hh
  unfold normalized
  linarith [mul_le_mul hq (simple_bound hv hq) (norm_nonneg _) (by norm_num)]

lemma normalized_remainder (hv : ProductData a μ v) (hq : |q| ≤ 1/900) :
    ‖double v q - ((lead n a:ℂ) + (q:ℂ) * cubic v a) * normalized v q‖ ≤
      8000000 * q^2 := by
  have H : double v q - ((lead n a:ℂ) + (q:ℂ) * cubic v a) * normalized v q =
      (double v q - (lead n a:ℂ) - 2 * (q:ℂ) * linear v) -
        Complex.I * (q:ℂ) * (lead n a:ℂ) * (simple v q - (lead n a:ℂ)) -
        Complex.I * (q:ℂ)^2 * simple v q * cubic v a := by
    unfold cubic normalized
    ring
  have h₁ : ‖Complex.I * (q:ℂ) * (lead n a:ℂ) * (simple v q - (lead n a:ℂ))‖ ≤
      774000 * q^2 := by
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (lead_bound hv) (abs_nonneg q))
      (simple_approx hv hq) (norm_nonneg _) (by positivity)).trans_eq
    rw [← sq_abs q]
    ring
  have h₂ : ‖Complex.I * (q:ℂ)^2 * simple v q * cubic v a‖ ≤ 4600000 * q^2 := by
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,one_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (simple_bound hv hq) (sq_nonneg q))
      (cubic_bound hv) (norm_nonneg _) (by positivity)).trans_eq
    ring
  rw [H]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) h₂).trans
  linarith only [double_approx hv hq, h₁, sq_nonneg q]

lemma quotient_error (hv : ProductData a μ v) (hq : |q| ≤ 1/900) :
    |(double v q / normalized v q).re - lead n a| ≤ 16000000 * q^2 := by
  have hl := normalized_lower hv hq
  have hn := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le hl)
  have he : ‖double v q / normalized v q - ((lead n a:ℂ) + (q:ℂ) * cubic v a)‖ ≤
      16000000 * q^2 := by
    rw [div_sub' hn, norm_div, mul_comm (normalized v q)]
    apply (div_le_div₀ (by positivity : 0 ≤ 8000000*q^2) (normalized_remainder hv hq)
      (by norm_num) hl).trans_eq
    ring
  have ht := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,cubic_zero hv] at ht
  simpa using ht

lemma box_response (hv : ProductData a μ v) (hq : |q| ≤ 1/900) :
    |lead n a / (1 - (q * (((n:ℝ)+1)/2))^2) - lead n a| ≤ 130000 * q^2 := by
  let b := ((n:ℝ)+1)/2
  have hn : (n:ℝ) ≤ 43 := by exact_mod_cast hv.size
  have hb : |b| ≤ 22 := by rw [abs_of_nonneg (by unfold b; positivity)]; unfold b; linarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) (arg_small hq hb) 2
  rw [sq_abs] at hs
  have ht : 1/2 ≤ 1 - (q*b)^2 := by linarith
  have hp : 0 < 1 - (q*b)^2 := by linarith
  have he : lead n a / (1-(q*b)^2) - lead n a =
      lead n a * (q*b)^2 / (1-(q*b)^2) := by
    rw [div_sub' hp.ne']
    congr 1
    ring
  have hc := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hc
  change |lead n a/(1-(q*b)^2)-lead n a| ≤ _
  rw [he,abs_div,abs_mul,abs_of_pos hp,abs_of_nonneg (sq_nonneg (q*b))]
  apply (div_le_div₀ (by positivity : 0 ≤ 129 * (q^2 * 22^2))
    (mul_le_mul (lead_bound hv) (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hc (sq_nonneg q)) (sq_nonneg _) (by norm_num)) (by norm_num) ht).trans
  linarith [sq_nonneg q]

theorem normalized_fourth (hv : ProductData a μ v) (hq : |q| ≤ 1/900) :
    |(double v q / normalized v q).re - lead n a / (1-(q*(((n:ℝ)+1)/2))^2)| ≤
      20000000 * q^2 := by
  apply (abs_sub_le _ (lead n a) _).trans
  rw [abs_sub_comm (lead n a)]
  exact (add_le_add (quotient_error hv hq) (box_response hv hq)).trans (by linarith [sq_nonneg q])

end WeightedHilbert.Rate.Product
