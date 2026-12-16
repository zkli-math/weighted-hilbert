import Mathlib.MeasureTheory.Integral.Bochner.Set
import WeightedHilbert.StoppingSlide

/-!
# Integrating the forward and backward passing costs

Section 6.2. The estimates require integrability of the base exponent
and finiteness of the stopping integral. They allow arbitrary measurable
corrections of the stated sign, including corrections on unbounded sets.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Stopping

variable {s sb : Ray} {p q y : ℝ}

lemma Good.k_le (hs : Good s p) {v : ℝ} (hv : 0 < v) : k s p v ≤ s.K v :=
  sub_le_self _ (mul_nonneg (ell_nonneg hs.ratio) (hs.R_nonneg v hv))

lemma Good.K_pos (hs : Good s p) {v : ℝ} (hv : 0 < v) : 0 < s.K v :=
  (hs.k_pos v hv).trans_le (hs.k_le hv)

lemma Good.k_int (hs : Good s p) : IntegrableOn (k s p) (Ioi 0) := by
  refine Integrable.mono' hs.K_int
    ((Integrable.aestronglyMeasurable hs.K_int).sub (hs.R_meas.const_mul (ell p))) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_
  rw [Real.norm_eq_abs, abs_of_pos (hs.k_pos v hv)]
  exact hs.k_le hv

lemma Good.saving_int (hs : Good s p) :
    IntegrableOn (fun v => ell p * s.R v) (Ioi 0) := by
  refine Integrable.mono' hs.K_int (hs.R_meas.const_mul (ell p)) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ell_nonneg hs.ratio) (hs.R_nonneg _ hv))]
  exact (sub_pos.mp (hs.k_pos _ hv)).le

def forward (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), f v / (1+y*v)^2

def backward (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ v in Ioo (0 : ℝ) (1/(2*y)), f v / (1-y*v)^2

def passing (s sb : Ray) (y p q : ℝ) : ℝ :=
  y * (forward (k s p) y + backward (k sb q) y)

lemma weighted_integrable {f g : ℝ → ℝ} {t : Set ℝ} {c : ℝ}
    (ht : MeasurableSet t) (hf : IntegrableOn f t) (hg : Measurable g)
    (hc : 0 < c) (h : ∀ v ∈ t, c ≤ g v) :
    IntegrableOn (fun v => f v / g v) t := by
  have hm := ((Integrable.aestronglyMeasurable hf).aemeasurable.div
    hg.aemeasurable).aestronglyMeasurable
  refine Integrable.mono' ((Integrable.norm hf).div_const c) hm ?_
  refine ae_restrict_of_forall_mem ht fun v hv => ?_
  rw [norm_div, Real.norm_eq_abs (g v), abs_of_pos (hc.trans_le (h v hv))]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hc (h v hv)

lemma forward_int {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hy : 0 ≤ y) :
    IntegrableOn (fun v => f v / (1+y*v)^2) (Ioi 0) := by
  refine weighted_integrable (g := fun v => (1 + y*v)^2) measurableSet_Ioi hf
    (by fun_prop) zero_lt_one ?_
  intro v hv
  have hv' : 0 < v := hv
  have h : 0 ≤ y*v := by positivity
  nlinarith [sq_nonneg (y*v)]

lemma backward_int {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hy : 0 < y) :
    IntegrableOn (fun v => f v / (1-y*v)^2) (Ioo 0 (1/(2*y))) := by
  refine weighted_integrable (g := fun v => (1 - y*v)^2) (c := 1/4) measurableSet_Ioo
    (hf.mono_set Ioo_subset_Ioi_self) (by fun_prop) (by norm_num) ?_
  intro v hv
  have h := (lt_div_iff₀ (by positivity : 0 < 2*y)).mp hv.2
  nlinarith [sq_nonneg (y*v-1/2)]

lemma max_integrable {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    IntegrableOn (fun v => f v / (max 1 v)^2) (Ioi 0) := by
  refine weighted_integrable (g := fun v => (max 1 v)^2) measurableSet_Ioi hf
    (by fun_prop) zero_lt_one ?_
  intro v _
  nlinarith [le_max_left (1 : ℝ) v]

lemma forward_lower {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hf0 : ∀ v, 0 < v → 0 ≤ f v) (hy : 0 < y) :
    1 / (1+y)^2 * (∫ v in Ioi (0 : ℝ), f v / (max 1 v)^2) ≤ forward f y := by
  unfold forward
  rw [← integral_const_mul]
  refine setIntegral_mono_on ((max_integrable hf).const_mul _) (forward_int hf hy.le)
    measurableSet_Ioi ?_
  intro v hv
  have hv' : 0 < v := hv
  have h1 : 1+y*v ≤ (1+y)*max 1 v := by
    rw [add_mul, one_mul]
    exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left (le_max_right _ _) hy.le)
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ 1+y*v) h1 2
  rw [div_mul_div_comm, one_mul, ← mul_pow]
  exact div_le_div_of_nonneg_left (hf0 _ hv) (by positivity) h2

/-- Formula (6.3), in units of distance to the initial site. -/
lemma passing_eq (hs : Good s p) (sb : Ray) (q : ℝ) (hy : 0 < y) :
    passing s sb y p q = y * J s sb y q - y * ell p * forward s.R y := by
  have he : forward (k s p) y = forward s.K y - ell p * forward s.R y := by
    have h : (fun v => k s p v / (1+y*v)^2) =
        fun v => s.K v / (1+y*v)^2 - (ell p*s.R v) / (1+y*v)^2 := by
      funext v
      exact sub_div _ _ _
    unfold forward
    rw [h, integral_sub (forward_int hs.K_int hy.le) (forward_int hs.saving_int hy.le)]
    simp only [mul_div_assoc, integral_const_mul]
  unfold passing
  rw [he]
  change y * (forward s.K y - ell p * forward s.R y + backward (k sb q) y) =
    y * (forward s.K y + backward (k sb q) y) - _
  ring

/-- A bound for the amount available for the continuation in Lemma 6.1. -/
lemma passing_with_saving (hs : Good s p) (sb : Ray) (q : ℝ) (hy : 0 < y) :
    passing s sb y p q +
      s.ξ * ell p * (y/(1+y)) * (1-y/(1+y)) ≤ y * J s sb y q := by
  have hg := forward_lower hs.saving_int
    (fun v hv => mul_nonneg (ell_nonneg hs.ratio) (hs.R_nonneg v hv)) hy
  have he : ell p * s.ξ ≤ ∫ v in Ioi (0 : ℝ), ell p * s.R v / (max 1 v)^2 := by
    simp only [mul_div_assoc, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hs.ξ_bound (ell_nonneg hs.ratio)
  have h := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1 / (1+y)^2)).trans hg) hy.le
  unfold forward at h
  simp only [mul_div_assoc, integral_const_mul] at h
  rw [passing_eq hs sb q hy]
  have heq : s.ξ * ell p * (y/(1+y)) * (1-y/(1+y)) =
      y * (1 / (1+y)^2 * (ell p * s.ξ)) := by
    field_simp
    ring
  rw [heq]
  unfold forward
  linarith

end WeightedHilbert.Stopping
