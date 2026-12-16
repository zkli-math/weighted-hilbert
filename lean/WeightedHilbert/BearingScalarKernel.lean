import WeightedHilbert.BearingScalarBasic

/-!
# Inverse-square integrals with a fixed interval

Once distances are measured in units of the row spacing, the forward
integral has denominator (s+v)^2 and the backward integral has
denominator (s-v)^2 with 0 < v < s/2.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Bearing.Scalar

variable {f : ℝ → ℝ} {s t d : ℝ}

def rightward (f : ℝ → ℝ) (s : ℝ) := ∫ v in Ioi (0:ℝ), f v / (s+v)^2
def leftward (f : ℝ → ℝ) (s : ℝ) := ∫ v in Ioo (0:ℝ) (s/2), f v / (s-v)^2

lemma forward_scale (hs : 0 < s) (f : ℝ → ℝ) :
    (fun v => (f v / (1 + 1/s*v)^2) / s^2) = (fun v => f v / (s+v)^2) := by
  funext v
  rw [div_div, ← mul_pow, show (1 + 1/s*v)*s = s+v by field_simp]

lemma backward_scale (hs : 0 < s) (f : ℝ → ℝ) :
    (fun v => (f v / (1 - 1/s*v)^2) / s^2) = (fun v => f v / (s-v)^2) := by
  funext v
  rw [div_div, ← mul_pow, show (1 - 1/s*v)*s = s-v by field_simp]

lemma cutoff_scale (hs : 0 < s) : 1/(2*(1/s)) = s/2 := by field_simp

lemma rightward_int (hf : RayEst f) (hs : 0 < s) :
    IntegrableOn (fun v => f v / (s+v)^2) (Ioi (0:ℝ)) := by
  have h := (Stopping.forward_int hf.int (one_div_pos.mpr hs).le).div_const (s^2)
  rw [forward_scale hs] at h
  exact h

lemma leftward_int (hf : RayEst f) (hs : 0 < s) :
    IntegrableOn (fun v => f v / (s-v)^2) (Ioo (0:ℝ) (s/2)) := by
  have h := (Stopping.backward_int hf.int (one_div_pos.mpr hs)).div_const (s^2)
  rw [backward_scale hs,cutoff_scale hs] at h
  exact h

lemma one_sq {x : ℝ} (hd : 0 < d) (hx : d/2 ≤ x) : 1/x^2 ≤ 4/d^2 := by
  have h := one_div_le_one_div_of_le (sq_pos_of_pos (half_pos hd))
    (pow_le_pow_left₀ (half_pos hd).le hx 2)
  exact h.trans_eq (by ring)

lemma one_shift {x y : ℝ} (hd : 1 ≤ d) (hx : d/2 ≤ x) (hy : x ≤ y) :
    |1/x^2 - 1/y^2| ≤ 16*(y-x)/d^2 := by
  have hx' : 0 < x := by linarith
  have hy' := hx'.trans_le hy
  have hx2 : 1/x ≤ 2 := (div_le_iff₀ hx').mpr (by linarith)
  have hy2 : 1/y ≤ 2 := (div_le_iff₀ hy').mpr (by linarith)
  have hd' : 0 < d := by linarith
  have hx4 := one_sq hd' hx
  have hy4 := one_sq hd' (hx.trans hy)
  have hn := one_div_le_one_div_of_le (sq_pos_of_pos hx') (pow_le_pow_left₀ hx'.le hy 2)
  rw [abs_of_nonneg (sub_nonneg.mpr hn)]
  calc
    _ = (y-x) * (1/x^2 * (1/y) + 1/y^2 * (1/x)) := by field_simp; ring
    _ ≤ (y-x) * (4/d^2 * 2 + 4/d^2 * 2) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul hx4 hy2 (by positivity) (by positivity))
        (mul_le_mul hy4 hx2 (by positivity) (by positivity))) (sub_nonneg.mpr hy)
    _ = _ := by ring

lemma ray_subset (hf : RayEst f) {S : Set ℝ} (hS : S ⊆ Ioi 0) :
    (∫ v in S, f v) ≤ 400 := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact hf.nn v hv
  exact (setIntegral_mono_set hf.int hnn (Filter.Eventually.of_forall hS)).trans hf.total

lemma bounded {S : Set ℝ} {p : ℝ → ℝ} (hf : RayEst f)
    (hS : S ⊆ Ioi 0) (hm : MeasurableSet S) (hd : 0 < d)
    (hp : ∀ v ∈ S, d/2 ≤ p v) (hi : IntegrableOn (fun v => f v / (p v)^2) S) :
    |∫ v in S, f v / (p v)^2| ≤ 1600/d^2 := by
  have h := (hf.int.mono_set hS).const_mul (4/d^2)
  have hn : 0 ≤ ∫ v in S, f v / (p v)^2 :=
    setIntegral_nonneg hm (fun v hv => div_nonneg (hf.nn _ (hS hv)) (sq_nonneg _))
  rw [abs_of_nonneg hn]
  refine le_trans (setIntegral_mono_on hi h hm (fun v hv => ?_)) ?_
  · rw [← mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (one_sq hd (hp v hv)) (hf.nn _ (hS hv))
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (ray_subset hf hS) (by positivity)).trans_eq (by ring)

lemma shift_bound {S : Set ℝ} {p q : ℝ → ℝ} (hf : RayEst f)
    (hS : S ⊆ Ioi 0) (hm : MeasurableSet S) (hd : 1 ≤ d) (hst : s ≤ t)
    (hp : ∀ v ∈ S, d/2 ≤ p v) (hq : ∀ v ∈ S, q v - p v = t-s)
    (hi : IntegrableOn (fun v => f v / (p v)^2) S)
    (hj : IntegrableOn (fun v => f v / (q v)^2) S) :
    |(∫ v in S, f v / (p v)^2) - (∫ v in S, f v / (q v)^2)| ≤ 6400*(t-s)/d^2 := by
  have h := (hf.int.mono_set hS).const_mul (16*(t-s)/d^2)
  rw [← integral_sub hi hj]
  refine le_trans abs_integral_le_integral_abs ?_
  refine le_trans (setIntegral_mono_on (hi.sub hj).abs h hm (fun v hv => ?_)) ?_
  · have he := hq v hv
    have hpq : p v ≤ q v := sub_nonneg.mp (he.symm ▸ sub_nonneg.mpr hst)
    have hb := one_shift hd (hp v hv) hpq
    rw [he] at hb
    change |f v / (p v)^2 - f v / (q v)^2| ≤ _
    rw [← mul_one_div, ← mul_one_div (f v) ((q v)^2), ← mul_sub, abs_mul,
      abs_of_nonneg (hf.nn _ (hS hv)), mul_comm]
    exact mul_le_mul_of_nonneg_right hb (hf.nn _ (hS hv))
  · rw [integral_const_mul]
    have h0 : 0 ≤ 16*(t-s)/d^2 := div_nonneg
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hst)) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left (ray_subset hf hS) h0).trans_eq (by ring)

end WeightedHilbert.Bearing.Scalar
