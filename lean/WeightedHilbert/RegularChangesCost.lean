import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import WeightedHilbert.Exterior
import WeightedHilbert.RegularProfilesBasic
import WeightedHilbert.Strings

/-!
# The stopping cost for the regular strings

Section 8.3. The chord estimate for the logarithmic loss uses the convexity
of the exponential, the concavity of the logarithm and a rational lower
bound on a finite exponential series.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.RegularChanges
open Stopping Strings Regular

variable {n : ℕ} {m : Fin n → ℝ} {p : ℝ}

lemma ratio (hp : p ∈ Icc η 1) : p ∈ Ioc (0 : ℝ) 1 :=
  ⟨lt_of_lt_of_le (by norm_num [η]) hp.1, hp.2⟩

lemma ell_bound (hp : p ∈ Icc η 1) : ell p ≤ 16 / 15 * (1 - p) := by
  have h := mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hp.1)
  unfold η at h
  rw [ell, sub_le_iff_le_add, div_le_iff₀ (ratio hp).1]
  nlinarith

lemma scale_bound (hp : p ∈ Icc η 1) :
    5/6 ≤ 1 - 5/2 * ell p ∧ 1 - 5/2 * ell p ≤ 1 := by
  have hp' := hp.1
  unfold η at hp'
  constructor
  · linarith [ell_bound hp]
  · linarith [ell_nonneg (ratio hp)]

/-- The logarithmic loss on the band is controlled by the chord. -/
lemma chord (hp : p ∈ Icc η 1) :
    -Real.log (1 - 5/2 * ell p) ≤ 16 * (1-p) * Real.log (6/5) := by
  let a := 16 * (1-p)
  have hp' := hp.1
  unfold η at hp'
  have ha : 0 ≤ a := by dsimp [a]; linarith [hp.2]
  have hb : 0 ≤ 1-a := by dsimp [a]; linarith
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (5/6 : ℝ) ∈ Ioi 0 by norm_num) (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    ha hb (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at h
  have hch : 0 < a * (5/6) + (1-a) * 1 := by linarith
  have hle : a * (5/6) + (1-a) * 1 ≤ 1 - 5/2 * ell p := by
    dsimp [a]
    linarith [ell_bound hp]
  rw [show (6/5 : ℝ) = (5/6 : ℝ)⁻¹ by norm_num, Real.log_inv, mul_neg]
  exact neg_le_neg (h.trans (Real.log_le_log hch hle))

lemma log_constant :
    16 * Real.log (6/5) * (2/3 + 32/25 - 1/16) < 11/2 - 1/1000000 := by
  have h : Real.log (6/5) < 182322 / 1000000 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 6/5)).mpr
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

lemma F_chord {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (ht' : t ≤ 1) :
    F (t * a) ≤ F a + -Real.log t := by
  have h := convexOn_exp.2 (mem_univ (-a)) (mem_univ 0)
    ht.le (sub_nonneg.mpr ht') (by ring)
  simp only [smul_eq_mul, mul_neg, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  have hp : 0 < 1 - Real.exp (-a) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  have h' := Real.log_le_log (mul_pos ht hp)
    (show t * (1 - Real.exp (-a)) ≤ 1 - Real.exp (-(t*a)) by linarith)
  rw [Real.log_mul ht.ne' hp.ne'] at h'
  unfold F
  linarith

lemma band_measurable : MeasurableSet band :=
  measurableSet_Icc.union measurableSet_Icc

lemma band_pos : band ⊆ Ioi 0 := by
  rintro v (h|h)
  · exact lt_of_lt_of_le (by norm_num) h.1
  · exact lt_of_lt_of_le (by norm_num) h.1

private lemma inv_square_tail {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun v : ℝ => 1/v^2) (Ici x) ∧
    (∫ v in Ici x, 1/v^2) = 1/x := by
  simpa only [sub_zero] using right_pole hx 1

private lemma inv_square_interval {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    IntegrableOn (fun v : ℝ => 1/v^2) (Icc x y) ∧
    (∫ v in Icc x y, 1/v^2) = 1/x - 1/y := by
  obtain ⟨hi, he⟩ := inv_square_tail hx
  refine ⟨hi.mono_set Icc_subset_Ici_self, ?_⟩
  rw [integral_Icc_eq_integral_Ico, ← Ici_diff_Ici,
    integral_diff measurableSet_Ici hi (Ici_subset_Ici.mpr hxy), he,
    (inv_square_tail (hx.trans_le hxy)).2]

lemma inv_square_band :
    IntegrableOn (band.indicator (fun v : ℝ => 1/v^2)) (Ioi 0) ∧
    (∫ v in Ioi (0 : ℝ), band.indicator (fun v => 1/v^2) v) =
      2/3 + 32/25 - 1/16 := by
  obtain ⟨hi, he⟩ := inv_square_interval (by norm_num : (0 : ℝ) < 3/8)
    (by norm_num : (3 : ℝ)/8 ≤ 1/2)
  obtain ⟨hj, hf⟩ := inv_square_interval (by norm_num : (0 : ℝ) < 25/32)
    (by norm_num : (25 : ℝ)/32 ≤ 16)
  have hd : Disjoint (Icc (3/8 : ℝ) (1/2)) (Icc (25/32) 16) := by
    exact disjoint_left.mpr fun v hv hw => by linarith [hv.2, hw.1]
  constructor
  · exact ((integrable_indicator_iff band_measurable).mpr (hi.union hj)).integrableOn
  · rw [setIntegral_indicator band_measurable, inter_eq_self_of_subset_right band_pos,
      band, setIntegral_union hd measurableSet_Icc hi hj, he, hf]
    norm_num

lemma R_nonneg (hm : ∀ i, 0 < m i) (i : Fin n) (v : ℝ) (hv : 0 < v) :
    0 ≤ R m i v := by
  by_cases he : i.val + 1 = n
  · simp [R, he]
  by_cases hv' : v ∈ band
  · simpa only [R, if_neg he, indicator_of_mem hv'] using
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 5/2) (K_pos hm i hv).le
  · simp [R, he, hv']

lemma R_int {u : Fin n → ℂ} (hmax : IsPhaseMax (grid n) 1 u)
    (hm : ∀ i, 0 < mass u i) (i : Fin n) :
    IntegrableOn (R (mass u) i) (Ioi 0) := by
  by_cases he : i.val + 1 = n
  · simp [R, he]
    exact integrable_zero _ _ _
  rw [R, if_neg he]
  exact ((K_int hmax hm i).const_mul _).indicator band_measurable

private lemma k_cases (m : Fin n → ℝ) (D : ℝ) (i : Fin n) (p v : ℝ) :
    k (ray m D i) p v = K m i v ∨
    v ∈ band ∧ k (ray m D i) p v = (1 - 5/2 * ell p) * K m i v := by
  by_cases he : i.val + 1 = n
  · left
    simp [k, ray, R, he]
  by_cases hv : v ∈ band
  · right
    refine ⟨hv, ?_⟩
    simp only [k, ray, R, if_neg he, indicator_of_mem hv]
    ring
  · left
    simp [k, ray, R, he, hv]

lemma k_lower (hm : ∀ i, 0 < m i) (D : ℝ) (i : Fin n) (hp : p ∈ Icc η 1)
    {v : ℝ} (hv : 0 < v) : 5/6 * K m i v ≤ k (ray m D i) p v := by
  rcases k_cases m D i p v with h | ⟨_, h⟩
  · rw [h]
    linarith [K_pos hm i hv]
  · rw [h]
    exact mul_le_mul_of_nonneg_right (scale_bound hp).1 (K_pos hm i hv).le

lemma k_pos (hm : ∀ i, 0 < m i) (D : ℝ) (i : Fin n) (hp : p ∈ Icc η 1)
    {v : ℝ} (hv : 0 < v) : 0 < k (ray m D i) p v :=
  lt_of_lt_of_le (mul_pos (by norm_num) (K_pos hm i hv)) (k_lower hm D i hp hv)

lemma cost_integrand (hm : ∀ i, 0 < m i) (D : ℝ) (i : Fin n) (hp : p ∈ Icc η 1)
    {v : ℝ} (hv : 0 < v) :
    F (k (ray m D i) p v) / v^2 ≤
      F (K m i v) / v^2 +
      -Real.log (1 - 5/2 * ell p) * band.indicator (fun v => 1/v^2) v := by
  have ht : 0 < 1 - 5/2 * ell p := lt_of_lt_of_le (by norm_num) (scale_bound hp).1
  rcases k_cases m D i p v with h | ⟨hv', h⟩
  · rw [h]
    refine le_add_of_nonneg_right (mul_nonneg (neg_nonneg.mpr
      (Real.log_nonpos ht.le (scale_bound hp).2)) ?_)
    by_cases hv' : v ∈ band
    · rw [indicator_of_mem hv']
      positivity
    · rw [indicator_of_notMem hv']
  · rw [h, indicator_of_mem hv', ← mul_div_assoc, mul_one, ← add_div]
    exact div_le_div_of_nonneg_right (F_chord (K_pos hm i hv) ht (scale_bound hp).2)
      (sq_nonneg _)

lemma cost_int_and_bound {u : Fin n → ℂ} (hmax : IsPhaseMax (grid n) 1 u)
    (hm : ∀ i, 0 < mass u i) (D : ℝ) (i : Fin n) (hp : p ∈ Icc η 1) :
    IntegrableOn (fun v => F (k (ray (mass u) D i) p v) / v^2) (Ioi 0) ∧
    A (ray (mass u) D i) p - A (ray (mass u) D i) 1 ≤
      -Real.log (1 - 5/2 * ell p) * (2/3 + 32/25 - 1/16) := by
  have hi := A_int hmax hm i
  have hj := inv_square_band.1.const_mul (-Real.log (1 - 5/2 * ell p))
  have hk : Measurable (k (ray (mass u) D i) p) := by
    have hR : Measurable (R (mass u) i) := by
      by_cases he : i.val + 1 = n
      · simp [R, he]
        exact measurable_const
      rw [R, if_neg he]
      exact (measurable_const.mul (measurable_K _ _)).indicator band_measurable
    exact (measurable_K _ _).sub (measurable_const.mul hR)
  have hf : Measurable (fun v => F (k (ray (mass u) D i) p v) / v^2) := by
    unfold F
    fun_prop
  have hg := fun v hv => cost_integrand hm D i hp (v := v) hv
  have hs : IntegrableOn (fun v => F (k (ray (mass u) D i) p v) / v^2) (Ioi 0) := by
    refine Integrable.mono' (hi.add hj) hf.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_
    have ha := k_pos hm D i hp hv
    have hb : 0 ≤ F (k (ray (mass u) D i) p v) :=
      neg_nonneg.mpr (Real.log_nonpos
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le)))
        (sub_le_self _ (Real.exp_pos _).le))
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hb (sq_nonneg _))]
    exact hg v hv
  refine ⟨hs, ?_⟩
  have h := setIntegral_mono_on hs (hi.add hj) measurableSet_Ioi hg
  simp only [Pi.add_apply, integral_add hi hj, integral_const_mul, inv_square_band.2] at h
  simp only [A, k_one]
  linarith only [h]

/-- Uniform estimate, including the unchanged ratio at the right endpoint. -/
theorem cost_change {u : Fin n → ℂ} (hmax : IsPhaseMax (grid n) 1 u)
    (hm : ∀ i, 0 < mass u i) (D : ℝ) (i : Fin n) (hp : p ∈ Icc η 1) :
    A (ray (mass u) D i) p - A (ray (mass u) D i) 1 ≤ (11/2 - 1/1000000) * (1-p) := by
  calc
    _ ≤ _ := (cost_int_and_bound hmax hm D i hp).2
    _ ≤ 16 * (1-p) * Real.log (6/5) * (2/3 + 32/25 - 1/16) :=
      mul_le_mul_of_nonneg_right (chord hp) (by norm_num)
    _ = 16 * Real.log (6/5) * (2/3 + 32/25 - 1/16) * (1-p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right log_constant.le (sub_nonneg.mpr hp.2)

end WeightedHilbert.RegularChanges
