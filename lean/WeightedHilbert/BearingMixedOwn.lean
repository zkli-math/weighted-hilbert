import WeightedHilbert.BearingMixedStandard

/-!
# Price of the observer's own row

For consecutive observers every other site lies strictly on one
side of the pair. The comparison can therefore be made term by term.
-/
noncomputable section
open MeasureTheory Set Filter
namespace WeightedHilbert.Bearing.Mixed
variable {k : ℕ} {A : Row k} {a μ L K : ℝ} {i j : Fin k}

def error (A : Row k) (L : ℝ) := 100000000*L*A.err

lemma consecutive (hij : i.val+1 = j.val) : i < j := by
  change i.val < j.val
  omega

lemma adj_error (hA : Sound A) (hij : i.val+1 = j.val) :
    |gap A i j-1| ≤ 200000*A.err := by
  simpa only [unit_gap hij] using gap_difference hA i j

lemma stop_close (hA : Sound A) (hij : i.val+1 = j.val) (l : Fin k)
    (hf : Control (visit a l) L) :
    Close (stopCut (gap A i j) (visit a l)) (stopCut (gap (standard k) i j) (visit a l))
      (error A L) := by
  have h₀ : visit a l 0 = 0 := by simp [visit]
  have h₁ := gap_lower hA (consecutive hij)
  have h₂ := gap_upper hA hij
  have hL := zero_lt_one.trans_le hf.one
  rw [unit_gap hij]
  refine ⟨stopCut_int hf h₀ h₁ h₂,stopCut_int hf h₀ le_rfl (by norm_num),
    le_trans (stopCut_compare hf h₀ h₁ h₂) ?_⟩
  unfold error
  linarith only [mul_le_mul_of_nonneg_left (adj_error hA hij) hL.le,mul_nonneg hL.le hA.nn]

lemma pass_close (hA : Sound A) (hij : i.val+1 = j.val) {u v : Fin k} (huv : u < v)
    (l : Fin k) (hf : Control (visit a l) L) :
    Close (passCut (gap A i j) (gap A u v) (visit a l))
      (passCut (gap (standard k) i j) (gap (standard k) u v) (visit a l)) (error A L) := by
  have h₁ := gap_lower hA (consecutive hij)
  have h₂ := gap_lower hA huv
  have h₃ := gap_lower (standard_sound hA.active) huv
  have hL := zero_lt_one.trans_le hf.one
  rw [unit_gap hij]
  refine ⟨passCut_int hf h₂ h₁,passCut_int hf h₃ le_rfl,
    le_trans (passCut_compare hf h₂ h₃ h₁) ?_⟩
  unfold error
  linarith only [mul_le_mul_of_nonneg_left (adj_error hA hij) hL.le,
    mul_le_mul_of_nonneg_left (gap_difference hA u v) hL.le,mul_nonneg hL.le hA.nn]

lemma left_close (hA : Sound A) (hij : i.val+1 = j.val) (hf : Control (visit a i) L) :
    Close (leftStop A a i j) (leftStop (standard k) a i j) (error A L) := by
  have hs := standard_sound hA.active
  rw [leftStop_eq hA,leftStop_eq hs]
  exact (stop_close hA hij i hf).affine _ _ hA.hp.ne' hs.hp.ne'

lemma right_close (hA : Sound A) (hij : i.val+1 = j.val) (hf : Control (visit a j.rev) L) :
    Close (rightStop A a i j) (rightStop (standard k) a i j) (error A L) := by
  have hs := standard_sound hA.active
  exact ((stop_close hA hij j.rev hf).affine _ _ (neg_ne_zero.mpr hA.hp.ne')
    (neg_ne_zero.mpr hs.hp.ne')).congr (rightStop_eq hA a i j) (rightStop_eq hs a i j)

lemma through_close (hA : Sound A) (hij : i.val+1 = j.val) (hf : ∀ l : Fin k, Control (visit a l) L)
    (l : Fin k) :
    Close (through A a i j l) (through (standard k) a i j l) (error A L) := by
  have hs := standard_sound hA.active
  have ht := consecutive hij
  by_cases hl : l < i
  · rw [through_left hA _ ht hl,through_left hs _ ht hl]
    exact (pass_close hA hij hl l (hf l)).affine _ _ hA.hp.ne' hs.hp.ne'
  by_cases hr : j < l
  · rw [through_right hA _ ht hr,through_right hs _ ht hr]
    exact (pass_close hA hij hr l.rev (hf l.rev)).affine _ _
      (neg_ne_zero.mpr hA.hp.ne') (neg_ne_zero.mpr hs.hp.ne')
  have he : l = i ∨ l = j := by omega
  rw [through_self hA a ht he,through_self hs a ht he]
  have hL := zero_lt_one.trans_le (hf i).one
  have hn := hA.nn
  exact Close.zero (by unfold error;positivity)

theorem own (hc : Crossing a μ) (hA : Sound A) (hij : i.val+1 = j.val)
    (hf : ∀ l : Fin k, Control (visit a l) L) (hK : 4500000000*L ≤ K) :
    Integrable (weighted (A.x i) (A.x j) (A.own a i) (A.own a j)) ∧
    |angle (A.x i) (A.x j) (A.own a i) (A.own a j) - reference a i j| ≤ K*A.err := by
  have hL := zero_lt_one.trans_le (hf i).one
  have hn := hA.nn
  have hk : (k:ℝ) ≤ 43 := by exact_mod_cast (show k ≤ 43 by have := hA.active;omega)
  have h := ((left_close hA hij (hf i)).add (right_close hA hij (hf j.rev))).add
    (Close.sum (through_close hA hij hf))
  have he : error A L + error A L + (k:ℝ) * error A L ≤ K*A.err := by
    unfold error
    linarith only [mul_le_mul_of_nonneg_right hk (mul_nonneg hL.le hn),
      mul_le_mul_of_nonneg_right hK hn]
  rw [← standard_angle hc hA.active i j,angle,angle,split_own A,split_own (standard k)]
  exact ⟨h.first,h.bound.trans he⟩

end WeightedHilbert.Bearing.Mixed
