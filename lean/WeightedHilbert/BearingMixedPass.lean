import WeightedHilbert.BearingMixedStop

/-!
# Passing contributions on the nearer half-line

In coordinates centered at the passing site, r is the distance to
the nearer observer. Both poles stay at distance at least 1/2.
-/
noncomputable section
open Set MeasureTheory
namespace WeightedHilbert.Bearing.Mixed
variable {b r l t L : ℝ} {f : ℝ → ℝ}

def passTerm (b r : ℝ) (f : ℝ → ℝ) (t : ℝ) := kernel r (r+b) t * f t

def passCut (b r : ℝ) (f : ℝ → ℝ) :=
  (Iio (r/2)).indicator (passTerm b r f)

lemma pass_dist (hr : 1 ≤ r) (hb : 1 ≤ b) (ht : t < r/2) :
    1/2 ≤ |t-r| ∧ 1/2 ≤ |t-(r+b)| := by
  exact ⟨by linarith [neg_le_abs (t-r)],by linarith [neg_le_abs (t-(r+b))]⟩

lemma pass_majorant (hr : 1 ≤ r) (hb : 1 ≤ b) (ht : t < r/2) :
    |passTerm b r f t| ≤ 4 * |f t| := by
  obtain ⟨h₁,h₂⟩ := pass_dist hr hb ht
  rw [passTerm,abs_mul]
  exact mul_le_mul_of_nonneg_right (kernel_abs h₁ h₂) (abs_nonneg _)

lemma passCut_int (hf : Control f L) (hr : 1 ≤ r) (hb : 1 ≤ b) : Integrable (passCut b r f) :=
  truncate_int ((measurable_kernel r (r+b)).aemeasurable.mul hf.pass_int.aemeasurable)
    (hf.pass_int.abs.const_mul 4) (fun _ ht => pass_majorant hr hb ht)

lemma inverse_lip {x y : ℝ} (hx : 1/2 ≤ |t-x|) (hy : 1/2 ≤ |t-y|) :
    |1/(t-y)-1/(t-x)| ≤ 4 * |y-x| := by
  have hx' : t ≠ x := sub_ne_zero.mp (abs_pos.mp (by linarith))
  have hy' : t ≠ y := sub_ne_zero.mp (abs_pos.mp (by linarith))
  rw [inverse_diff hx' hy']
  calc
    _ ≤ |y-x| / ((1/2)*(1/2)) := by
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
        (mul_le_mul hy hx (by norm_num) (abs_nonneg _))
    _ = _ := by ring

lemma pass_difference (hr : 1 ≤ r) (hl : 1 ≤ l) (hb : 1 ≤ b)
    (ht : t < r/2) (ht' : t < l/2) :
    |passTerm b r f t - passTerm 1 l f t| ≤ (8* |r-l| + 4* |b-1|) * |f t| := by
  rw [passTerm,passTerm,← sub_mul,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  obtain ⟨h₁,h₂⟩ := pass_dist hr hb ht
  obtain ⟨h₃,h₄⟩ := pass_dist hl le_rfl ht'
  rw [kernel,kernel,sub_sub_sub_comm]
  apply le_trans (abs_sub _ _)
  have he : |r+b-(l+1)| ≤ |r-l| + |b-1| := by
    rw [add_sub_add_comm]
    exact abs_add_le _ _
  linarith only [he,inverse_lip h₃ h₁,inverse_lip h₄ h₂]

lemma pass_edge (hf : Control f L) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (ht : (1:ℝ)/2 ≤ t) (ht' : t < r/2) : |passTerm b r f t| ≤ 112 := by
  have he : 7/t^2 ≤ 28 :=
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℝ) < ((1:ℝ)/2)^2)
      (pow_le_pow_left₀ (by norm_num) ht 2)).trans (by norm_num)
  exact (pass_majorant hr hb ht').trans (by linarith [(hf.pass_pt t).trans he])

lemma passCut_compare (hf : Control f L) (hr : 1 ≤ r) (hl : 1 ≤ l) (hb : 1 ≤ b) :
    |(∫ t, passCut b r f t) - ∫ t, passCut 1 l f t| ≤
      64*L*(|r-l| + |b-1|) := by
  have h := truncate_compare (passCut_int hf hr hb) (passCut_int hf hl le_rfl)
    (hf.pass_int.abs.const_mul (8* |r-l| + 4* |b-1|))
    (fun _ => by positivity) (by norm_num : (0:ℝ) ≤ 112)
    (fun _ ht ht' => pass_difference hr hl hb ht ht')
    (fun _ _ ht => pass_edge hf hr hb (by linarith) ht)
    (fun _ _ ht => pass_edge hf hl le_rfl (by linarith) ht)
  apply le_trans h
  rw [integral_const_mul,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he := mul_le_mul_of_nonneg_left hf.pass_cost
    (by positivity : 0 ≤ 8* |r-l| + 4* |b-1|)
  linarith only [he,mul_le_mul_of_nonneg_left hf.one (abs_nonneg (r-l)),
    mul_le_mul_of_nonneg_left hf.one (abs_nonneg (b-1)),abs_nonneg (b-1)]

end WeightedHilbert.Bearing.Mixed
