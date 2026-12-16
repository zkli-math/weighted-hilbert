import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import WeightedHilbert.RegularMomentTaylor

/-!
# Exact integration of the weighted tangent polynomial

The argument of the Boolean is true for the right endpoint.
-/
noncomputable section
open Set MeasureTheory
namespace WeightedHilbert.RegularMoment

def center (l r : ℝ) := (l+r)/2

def half (l r : ℝ) := (r-l)/2

def hat (dest : Bool) (l r v : ℝ) :=
  if dest then (v-l)/(r-l) else (r-v)/(r-l)

def orient (dest : Bool) : ℝ := if dest then 1 else -1

theorem hat_nonneg {l r v : ℝ} (hv : v ∈ Ioo l r) (dest : Bool) :
    0 ≤ hat dest l r v := by
  have h := sub_pos.mpr (hv.1.trans hv.2)
  unfold hat
  split
  · exact div_nonneg (sub_nonneg.mpr hv.1.le) h.le
  · exact div_nonneg (sub_nonneg.mpr hv.2.le) h.le

theorem hat_cont (dest : Bool) (l r : ℝ) : Continuous (hat dest l r) := by
  unfold hat
  cases dest <;> simp <;> fun_prop

private def polyPrim (z w u d b v : ℝ) : ℝ :=
  u/2 * (v-z) + (d/4+w*u/2)*(v-z)^2 +
  (b/12+w*d/3)*(v-z)^3 + (w*b/8)*(v-z)^4

private theorem polyPrim_deriv (z w u d b v : ℝ) :
    HasDerivAt (polyPrim z w u d b)
      ((1/2 + w*(v-z)) * tangent z u d b v) v := by
  have hv := (hasDerivAt_id' v).sub_const z
  refine ((((hv.const_mul (u/2)).fun_add
    ((hv.fun_pow 2).const_mul (d/4+w*u/2))).fun_add
    ((hv.fun_pow 3).const_mul (b/12+w*d/3))).fun_add
    ((hv.fun_pow 4).const_mul (w*b/8))).congr_deriv ?_
  unfold tangent
  norm_num
  ring

def smoothMoment (dest : Bool) (l r u d b : ℝ) : ℝ :=
  let h := half l r
  u*h + b*h^3/6 + orient dest * (d*h^2/3)

variable {l r : ℝ}

theorem hat_poly_int (dest : Bool) (l r u d b : ℝ) :
    IntegrableOn (fun v => hat dest l r v * tangent (center l r) u d b v) (Ioo l r) := by
  have ht : Continuous (tangent (center l r) u d b) := by unfold tangent; fun_prop
  exact ((hat_cont dest l r).mul ht).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem hat_poly (dest : Bool) (hlr : l < r) (u d b : ℝ) :
    (∫ v in Ioo l r, hat dest l r v * tangent (center l r) u d b v) =
      smoothMoment dest l r u d b := by
  let z := center l r
  let w := orient dest / (r-l)
  have hp := sub_pos.mpr hlr
  have he (v : ℝ) : hat dest l r v = 1/2 + w*(v-z) := by
    unfold hat w z center orient
    split <;> field_simp <;> ring
  have hd (v : ℝ) (_ : v ∈ uIcc l r) :
      HasDerivAt (polyPrim z w u d b)
        (hat dest l r v * tangent (center l r) u d b v) v := by
    rw [he]
    exact polyPrim_deriv _ _ _ _ _ _
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hlr.le).mpr
    (hat_poly_int dest l r u d b)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_of_le hlr.le, integral_Ioc_eq_integral_Ioo] at hint
  refine hint.trans ?_
  unfold polyPrim smoothMoment
  rw [show r - z = half l r by unfold z center half; ring,
    show l - z = -half l r by unfold z center half; ring]
  have hw : w * half l r = orient dest / 2 := by unfold w half; field_simp
  rw [show orient dest = 2 * (w * half l r) by linarith]
  ring

end WeightedHilbert.RegularMoment
