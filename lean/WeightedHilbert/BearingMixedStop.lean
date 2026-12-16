import WeightedHilbert.BearingMixedTruncate

/-!
# Stopping at the nearer member of the pair

In centered coordinates the gap b lies in [1,2]. The cost divided by
t² controls both the integral and the perturbation at the pole t=0.
-/
noncomputable section
open Set MeasureTheory Filter
namespace WeightedHilbert.Bearing.Mixed
variable {b L t : ℝ} {f : ℝ → ℝ}

lemma kernel_abs {x y t : ℝ} (hx : 1/2 ≤ |t-x|) (hy : 1/2 ≤ |t-y|) :
    |kernel x y t| ≤ 4 := by
  apply le_trans (abs_sub (1/(t-y)) (1/(t-x)))
  rw [abs_div,abs_div,abs_one]
  linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2) hx,
    one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2) hy]

lemma left_dist (hb : 1 ≤ b) (ht : t < b/2) : |t| ≤ |t-b| := by
  rw [abs_le]
  exact ⟨by linarith [neg_le_abs (t-b)], by linarith [neg_le_abs (t-b)]⟩

def stopTerm (b : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  kernel 0 b t * Stopping.F (f t)

def stopCut (b : ℝ) (f : ℝ → ℝ) :=
  (Iio (b/2)).indicator (stopTerm b f)

lemma stop_majorant (hb : 1 ≤ b) (hb' : b ≤ 2) (hf : f 0 = 0) (ht : t < b/2) :
    |stopTerm b f t| ≤ 2 * |Stopping.F (f t)/t^2| := by
  by_cases h : t = 0
  · simp [h,stopTerm,hf,Stopping.F]
  have h₀ := abs_pos.mpr h
  have h₁ := left_dist hb ht
  rw [stopTerm,kernel_eq h (by linarith : t ≠ b),sub_zero,sub_zero,abs_mul,abs_div,
    abs_mul,abs_of_pos (show 0 < b by linarith)]
  calc
    _ ≤ 2/(|t-b| * |t|) * |Stopping.F (f t)| := by
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb' (by positivity))
        (abs_nonneg _)
    _ ≤ 2/(|t| * |t|) * |Stopping.F (f t)| := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right h₁ h₀.le)) (abs_nonneg _)
    _ = _ := by rw [abs_div,abs_pow,sq]; ring

lemma stopCut_int (hf : Control f L) (h₀ : f 0 = 0) (hb : 1 ≤ b) (hb' : b ≤ 2) :
    Integrable (stopCut b f) :=
  truncate_int ((measurable_kernel 0 b).aemeasurable.mul
    (measurable_stop.comp_aemeasurable hf.pass_int.aemeasurable))
    (hf.stop_int.abs.const_mul 2) (fun _ ht => stop_majorant hb hb' h₀ ht)

lemma stop_difference (hb : 1 ≤ b) (h₀ : f 0 = 0) (ht : t < b/2) (ht' : t < 1/2) :
    |stopTerm b f t - stopTerm 1 f t| ≤ |b-1| * |Stopping.F (f t)/t^2| := by
  by_cases h : t = 0
  · simp [h,stopTerm,h₀,Stopping.F]
  have hp := abs_pos.mpr h
  rw [stopTerm,stopTerm,← sub_mul,abs_mul,kernel,kernel,sub_sub_sub_cancel_right,
    inverse_diff (by linarith : t ≠ 1) (by linarith : t ≠ b)]
  calc
    _ ≤ |b-1| / (|t| * |t|) * |Stopping.F (f t)| := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (mul_le_mul (left_dist hb ht) (left_dist le_rfl ht') hp.le (abs_nonneg _))) (abs_nonneg _)
    _ = _ := by rw [abs_div,abs_pow,sq];ring

lemma stopCut_compare (hf : Control f L) (h₀ : f 0 = 0) (hb : 1 ≤ b) (hb' : b ≤ 2) :
    |(∫ t, stopCut b f t) - ∫ t, stopCut 1 f t| ≤ 401*L* |b-1| := by
  have hterm (t : ℝ) (ht : (1:ℝ)/2 ≤ t) (ht' : t < b/2) : |stopTerm b f t| ≤ 800 := by
    have h₁ := hf.stop_pt t ⟨ht,by linarith⟩
    have h₂ : |kernel 0 b t| ≤ 4 :=
      kernel_abs (by linarith [le_abs_self (t-0)]) (by linarith [neg_le_abs (t-b)])
    rw [stopTerm,abs_mul]
    exact (mul_le_mul h₂ h₁ (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h := truncate_compare (stopCut_int hf h₀ hb hb')
    (stopCut_int hf h₀ le_rfl (by norm_num)) (hf.stop_int.abs.const_mul |b-1|)
    (fun _ => by positivity) (by norm_num : (0:ℝ) ≤ 800)
    (fun _ ht ht' => stop_difference hb h₀ ht ht') hterm (fun _ _ _ => by linarith)
  apply le_trans h
  rw [integral_const_mul,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_left hf.stop_cost (abs_nonneg (b-1)),
    mul_le_mul_of_nonneg_left hf.one (abs_nonneg (b-1))]

end WeightedHilbert.Bearing.Mixed
