import WeightedHilbert.RegularMomentPrimitive

/-!
# Removing and integrating the logarithmic singularity

The primitives are continuous at zero. The derivative equalities are needed
only at positive interior points.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.RegularMoment

def logZero (v : ℝ) := 2*v*(1-Real.log v)
def logFirst (v : ℝ) := v^2*(1/2-Real.log v)

theorem logZero_cont : Continuous logZero := by
  have h : logZero = (fun v => 2*(v-v*Real.log v)) := by
    funext v
    unfold logZero
    ring
  rw [h]
  exact continuous_const.mul (continuous_id.sub Real.continuous_mul_log)

theorem logFirst_cont : Continuous logFirst := by
  have h : logFirst = (fun v => v*(v*(1/2)-v*Real.log v)) := by
    funext v
    unfold logFirst
    ring
  rw [h]
  exact continuous_id.mul ((continuous_id.mul continuous_const).sub Real.continuous_mul_log)

theorem logZero_deriv {v : ℝ} (hv : 0 < v) :
    HasDerivAt logZero (-2 * Real.log v) v := by
  refine (((hasDerivAt_id' v).const_mul 2).fun_mul
    ((Real.hasDerivAt_log hv.ne').const_sub 1)).congr_deriv ?_
  field_simp
  ring

theorem logFirst_deriv {v : ℝ} (hv : 0 < v) :
    HasDerivAt logFirst (v * (-2 * Real.log v)) v := by
  refine (((hasDerivAt_id' v).fun_pow 2).fun_mul
    ((Real.hasDerivAt_log hv.ne').const_sub (1/2))).congr_deriv ?_
  norm_num
  field_simp
  ring

def singularMoment (small dest : Bool) (l r : ℝ) :=
  if small then
    let u := logZero r - logZero l
    let v := logFirst r - logFirst l
    if dest then (v-l*u)/(r-l) else (r*u-v)/(r-l)
  else 0

private def logPrimitive (dest : Bool) (l r x : ℝ) :=
  if dest then (logFirst x - l*logZero x)/(r-l)
  else (r*logZero x - logFirst x)/(r-l)

private theorem logPrimitive_cont (dest : Bool) (l r : ℝ) :
    Continuous (logPrimitive dest l r) := by
  unfold logPrimitive
  cases dest
  · exact ((continuous_const.mul logZero_cont).sub logFirst_cont).div_const _
  · exact (logFirst_cont.sub (continuous_const.mul logZero_cont)).div_const _

private theorem logPrimitive_deriv (dest : Bool) (l r : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (logPrimitive dest l r) (hat dest l r v * singular true v) v := by
  cases dest
  · refine ((((logZero_deriv hv).const_mul r).fun_sub (logFirst_deriv hv)).div_const
      (r-l)).congr_deriv ?_
    simp [hat, singular]
    ring
  · refine (((logFirst_deriv hv).fun_sub ((logZero_deriv hv).const_mul l)).div_const
      (r-l)).congr_deriv ?_
    simp [hat, singular]
    ring

variable {l r : ℝ}

theorem hat_singular_int (small dest : Bool) (hlr : l < r) :
    IntegrableOn (fun v => hat dest l r v * singular small v) (Ioo l r) := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hlr.le).mp
  cases small
  · simp [singular]
  · exact (intervalIntegral.intervalIntegrable_log'.const_mul (-2)).continuousOn_mul
      (hat_cont dest l r).continuousOn

theorem hat_singular (small dest : Bool) (hl : 0 ≤ l) (hlr : l < r) :
    (∫ v in Ioo l r, hat dest l r v * singular small v) =
      singularMoment small dest l r := by
  cases small
  · simp [singular, singularMoment]
  · have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hlr.le).mpr
      (hat_singular_int true dest hlr)
    have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr.le
      (logPrimitive_cont dest l r).continuousOn
      (fun x hx => logPrimitive_deriv dest l r (hl.trans_lt hx.1)) hi
    rw [intervalIntegral.integral_of_le hlr.le, integral_Ioc_eq_integral_Ioo] at ht
    refine ht.trans ?_
    cases dest <;> simp [logPrimitive, singularMoment] <;> ring

end WeightedHilbert.RegularMoment
