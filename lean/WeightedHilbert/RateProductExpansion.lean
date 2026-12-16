import WeightedHilbert.RateProductGeometry

/-!
# Quantitative expansions at infinity

Set q = r/(z-t) for a translated string. The first two normalized sums
have explicit remainders throughout the range |q| ≤ 1/900.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators
namespace WeightedHilbert.Rate.Product

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n k : ℕ}
variable {a μ C ε : ℝ} {v : Fin n → ℂ} {t r : ι → ℝ}

variable {q : ℝ}

def lead (n : ℕ) (a : ℝ) : ℝ := a * ((n:ℝ)+1)

def linear (v : Fin n → ℂ) : ℂ := ∑ j, (mid n j:ℂ) * v j

def simple (v : Fin n → ℂ) (q : ℝ) : ℂ :=
  ∑ j, v j / ((1 - q * mid n j:ℝ):ℂ)

def double (v : Fin n → ℂ) (q : ℝ) : ℂ :=
  ∑ j, v j / ((1 - q * mid n j:ℝ):ℂ)^2

lemma lead_bound (hv : ProductData a μ v) : |lead n a| ≤ 129 := by
  have hs := uniform_sum hv.size (by norm_num : (0:ℝ) ≤ 3) (val_norm hv)
  rw [hv.sum,Complex.norm_real,Real.norm_eq_abs] at hs
  unfold lead
  linarith

lemma linear_bound (hv : ProductData a μ v) : ‖linear v‖ ≤ 3000 := by
  apply le_trans (uniform_sum hv.size (by norm_num : (0:ℝ) ≤ 22 * 3) ?_) (by norm_num)
  intro j
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (small_mid hv.size j) (val_norm hv j) (norm_nonneg _) (by norm_num)

lemma linear_zero (hv : ProductData a μ v) : (linear v).re = 0 := by
  have he : linear v = -conj (linear v) := by
    rw [linear, map_sum, ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
    change (mid n j:ℂ) * v j = -conj ((mid n j.rev:ℂ) * v j.rev)
    rw [mid_rev, hv.reflect]
    simp
  have h := congrArg Complex.re he
  simp only [Complex.neg_re, Complex.conj_re] at h
  linarith

lemma arg_small (hq : |q| ≤ 1/900) {x : ℝ} (hx : |x| ≤ 22) : |q*x| ≤ 1/2 := by
  rw [abs_mul]
  exact (mul_le_mul hq hx (abs_nonneg _) (by norm_num)).trans (by norm_num)

lemma denom_small (hq : |q| ≤ 1/900) {x : ℝ} (hx : |x| ≤ 22) :
    1/2 ≤ 1-q*x := by linarith [(abs_le.mp (arg_small hq hx)).2]

lemma simple_scalar {x : ℝ} (hx : |x| ≤ 22) {u : ℂ} (hu : ‖u‖ ≤ 3)
    (hq : |q| ≤ 1/900) :
    ‖u / ((1 - q*x:ℝ):ℂ) - u‖ ≤ 132 * |q| := by
  have hh := denom_small hq hx
  have hp : 0 < 1-q*x := by linarith
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  have he : u / ((1-q*x:ℝ):ℂ) - u = ((q*x:ℝ):ℂ) * u / ((1-q*x:ℝ):ℂ) := by
    rw [sub_eq_iff_eq_add,div_eq_iff hn,add_mul,div_mul_cancel₀ _ hn]
    push_cast
    ring
  rw [he,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,abs_mul]
  exact (div_le_div₀ (by positivity : 0 ≤ |q| * 22 * 3)
    (mul_le_mul (mul_le_mul_of_nonneg_left hx (abs_nonneg q)) hu (norm_nonneg _)
      (by positivity)) (by norm_num) hh).trans_eq (by ring)

lemma double_scalar {x : ℝ} (hx : |x| ≤ 22) {u : ℂ} (hu : ‖u‖ ≤ 3)
    (hq : |q| ≤ 1/900) :
    ‖u / ((1 - q*x:ℝ):ℂ)^2 - u - 2 * (q:ℂ) * ((x:ℂ) * u)‖ ≤ 24000 * q^2 := by
  have hh := denom_small hq hx
  have hp : 0 < 1-q*x := by linarith
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  have he : u / ((1-q*x:ℝ):ℂ)^2 - u - 2*(q:ℂ)*((x:ℂ)*u) =
      ((q*x:ℝ):ℂ)^2 * ((3-2*(q*x):ℝ):ℂ) * u / ((1-q*x:ℝ):ℂ)^2 := by
    field_simp
    push_cast
    ring
  have ht : |3-2*(q*x)| ≤ 4 := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (arg_small hq hx)).1, (abs_le.mp (arg_small hq hx)).2]
  have hu' : |q*x|^2 ≤ q^2 * 22^2 := by
    rw [abs_mul,mul_pow,sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx 2) (sq_nonneg _)
  rw [he,norm_div,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hp]
  apply (div_le_div₀ (by positivity : 0 ≤ q^2 * 22^2 * 4 * 3)
    (mul_le_mul (mul_le_mul hu' ht (abs_nonneg _) (by positivity)) hu (norm_nonneg _)
      (by positivity)) (by norm_num) (pow_le_pow_left₀ (by norm_num) hh 2)).trans
  ring_nf
  linarith [sq_nonneg q]

lemma simple_approx (hv : ProductData a μ v) (hq : |q| ≤ 1/900) :
    ‖simple v q - (lead n a:ℂ)‖ ≤ 6000 * |q| := by
  rw [simple,lead,← hv.sum, ← Finset.sum_sub_distrib]
  exact (uniform_sum hv.size (by positivity : 0 ≤ 132*|q|)
    (fun j => simple_scalar (small_mid hv.size j) (val_norm hv j) hq)).trans
      (by linarith [abs_nonneg q])

lemma simple_bound (hv : ProductData a μ v) (hq : |q| ≤ 1/900) :
    ‖simple v q‖ ≤ 200 := by
  have ht := norm_sub_norm_le (simple v q) (lead n a:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at ht
  linarith [simple_approx hv hq,lead_bound hv]

lemma double_approx (hv : ProductData a μ v) (hq : |q| ≤ 1/900) :
    ‖double v q - (lead n a:ℂ) - 2 * (q:ℂ) * linear v‖ ≤ 2000000 * q^2 := by
  rw [double,linear,lead,← hv.sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact (uniform_sum hv.size (by positivity : 0 ≤ 24000*q^2)
    (fun j => double_scalar (small_mid hv.size j) (val_norm hv j) hq)).trans
      (by linarith [sq_nonneg q])

end WeightedHilbert.Rate.Product
