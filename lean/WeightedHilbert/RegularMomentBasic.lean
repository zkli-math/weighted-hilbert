import WeightedHilbert.RegularProfilesBasic

/-!
# The two moments on each interval in Appendix C.1

All integrations in this file use the open interval. Changing an endpoint
value of the profile does not affect the moments.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.RegularMoment

variable {n : ℕ}

def left (m : Fin n → ℝ) (i : Fin n) (l r : ℝ) : ℝ :=
  ∫ v in Ioo l r, ((r-v)/(r-l)) * Regular.K m i v

def right (m : Fin n → ℝ) (i : Fin n) (l r : ℝ) : ℝ :=
  ∫ v in Ioo l r, ((v-l)/(r-l)) * Regular.K m i v

variable {m : Fin n → ℝ} {i : Fin n} {l r : ℝ}

theorem left_int (hK : IntegrableOn (Regular.K m i) (Ioi 0)) (hl : 0 ≤ l) (hlr : l < r) :
    IntegrableOn (fun v => ((r-v)/(r-l)) * Regular.K m i v) (Ioo l r) := by
  have hi : IntegrableOn (Regular.K m i) (Ioo l r) :=
    hK.mono_set (fun _ hv => hl.trans_lt hv.1)
  refine Integrable.bdd_mul' (c := 1) hi (by fun_prop) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun v hv => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hv.2.le)
    (sub_nonneg.mpr hlr.le))]
  exact (div_le_one (sub_pos.mpr hlr)).mpr (sub_le_sub_left hv.1.le _)

theorem right_int (hK : IntegrableOn (Regular.K m i) (Ioi 0)) (hl : 0 ≤ l) (hlr : l < r) :
    IntegrableOn (fun v => ((v-l)/(r-l)) * Regular.K m i v) (Ioo l r) := by
  have hi : IntegrableOn (Regular.K m i) (Ioo l r) :=
    hK.mono_set (fun _ hv => hl.trans_lt hv.1)
  refine Integrable.bdd_mul' (c := 1) hi (by fun_prop) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun v hv => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hv.1.le)
    (sub_nonneg.mpr hlr.le))]
  exact (div_le_one (sub_pos.mpr hlr)).mpr (sub_le_sub_right hv.2.le _)

theorem left_nonneg (hm : ∀ j, 0 < m j) (hl : 0 ≤ l) (hlr : l < r) :
    0 ≤ left m i l r := by
  refine setIntegral_nonneg measurableSet_Ioo fun v hv => ?_
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hv.2.le) (sub_nonneg.mpr hlr.le))
    (Regular.K_pos hm i (hl.trans_lt hv.1)).le

theorem right_nonneg (hm : ∀ j, 0 < m j) (hl : 0 ≤ l) (hlr : l < r) :
    0 ≤ right m i l r := by
  refine setIntegral_nonneg measurableSet_Ioo fun v hv => ?_
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hv.1.le) (sub_nonneg.mpr hlr.le))
    (Regular.K_pos hm i (hl.trans_lt hv.1)).le

/-- Exact integration of the chord with endpoint values x and y. -/
theorem chord (hK : IntegrableOn (Regular.K m i) (Ioi 0)) (hl : 0 ≤ l) (hlr : l < r)
    (x y : ℝ) :
    x * left m i l r + y * right m i l r =
      ∫ v in Ioo l r, (x * ((r-v)/(r-l)) + y * ((v-l)/(r-l))) * Regular.K m i v := by
  unfold left right
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((left_int hK hl hlr).const_mul _) ((right_int hK hl hlr).const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
  dsimp
  ring

theorem left_add_right (hK : IntegrableOn (Regular.K m i) (Ioi 0))
    (hl : 0 ≤ l) (hlr : l < r) :
    left m i l r + right m i l r = ∫ v in Ioo l r, Regular.K m i v := by
  have ht := chord hK hl hlr 1 1
  rw [one_mul, one_mul] at ht
  refine ht.trans (setIntegral_congr_fun measurableSet_Ioo fun v _ => ?_)
  have hp := sub_pos.mpr hlr
  field_simp
  ring

theorem first_moment (hK : IntegrableOn (Regular.K m i) (Ioi 0))
    (hl : 0 ≤ l) (hlr : l < r) :
    l * left m i l r + r * right m i l r = ∫ v in Ioo l r, v * Regular.K m i v := by
  refine (chord hK hl hlr l r).trans (setIntegral_congr_fun measurableSet_Ioo fun v _ => ?_)
  have hp := sub_pos.mpr hlr
  field_simp
  ring

end WeightedHilbert.RegularMoment
