import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import WeightedHilbert.TabLift
import WeightedHilbert.TabPoint
import WeightedHilbert.StoppingKernels

/-!
# Convexity of the stopping loss

The correction interpolates exactly between K and L. Jensen's inequality
then applies to the stopping integral, with no assumptions about the
relative sizes of the two rounded upper bounds.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Tab
open Strings Stopping

private theorem one_sub_exp_pos {u : ℝ} (hu : 0 < u) : 0 < 1 - Real.exp (-u) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu))

theorem F_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ F u :=
  neg_nonneg.mpr (Real.log_nonpos (one_sub_exp_pos hu).le
    (sub_le_self _ (Real.exp_pos _).le))

theorem F_convex {u v r : ℝ} (hu : 0 < u) (hv : 0 < v) (hr : r ∈ Icc (0 : ℝ) 1) :
    F ((1-r)*u+r*v) ≤ (1-r)*F u+r*F v := by
  have h₁ := one_sub_exp_pos hu
  have h₂ := one_sub_exp_pos hv
  have h := convexOn_exp.2 (mem_univ (-u)) (mem_univ (-v))
    (sub_nonneg.mpr hr.2) hr.1 (by ring)
  have k := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1 - Real.exp (-u) ∈ Ioi (0:ℝ) from h₁)
    (show 1 - Real.exp (-v) ∈ Ioi (0:ℝ) from h₂)
    (sub_nonneg.mpr hr.2) hr.1 (by ring)
  simp only [smul_eq_mul,mul_neg,← neg_add] at h k
  have hp : 0 < (1-r)*(1-Real.exp (-u)) + r*(1-Real.exp (-v)) := by
    rcases hr.1.eq_or_lt with he|he
    · subst r
      simpa using h₁
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr.2) h₁.le) (mul_pos he h₂)
  have hl := Real.log_le_log hp (show _ ≤ 1-Real.exp (-((1-r)*u+r*v)) by linarith only [h])
  unfold F
  linarith only [k,hl]

theorem ell_ratio {p : ℝ} (hp : p ∈ Icc ρ 1) : ell p / ell ρ ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg (ell_nonneg ⟨rho_pos.trans_le hp.1,hp.2⟩) ell_rho_pos.le
  · rw [div_le_iff₀ ell_rho_pos,one_mul,ell,ell]
    exact sub_le_sub_right (one_div_le_one_div_of_le rho_pos hp.1) 1

variable {s : Row} {X : Set ℝ} {p : ℝ}

theorem Row.k_mix (s : Row) (p v : ℝ) :
    k s.ray p v = (1-ell p/ell ρ)*s.K v + (ell p/ell ρ)*s.L v := by
  unfold k ray
  dsimp only
  ring

theorem Row.Valid.K_pos (hs : s.Valid X) {v : ℝ} (hv : 0 < v) : 0 < s.K v :=
  (hs.pos v hv).trans_le (hs.le v hv)

theorem Row.Valid.k_pos (hs : s.Valid X) (hp : p ∈ Icc ρ 1)
    {v : ℝ} (hv : 0 < v) : 0 < k s.ray p v := by
  rw [s.k_mix]
  have h := mul_nonneg (sub_nonneg.mpr (ell_ratio hp).2) (sub_nonneg.mpr (hs.le v hv))
  linarith only [hs.pos v hv,h]

theorem Row.Valid.R_nonneg (hs : s.Valid X) {v : ℝ} (hv : 0 < v) : 0 ≤ s.ray.R v :=
  div_nonneg (sub_nonneg.mpr (hs.le v hv)) ell_rho_pos.le

private theorem Row.Valid.majorant (hs : s.Valid X) (hp : p ∈ Icc ρ 1)
    {v : ℝ} (hv : 0 < v) :
    F (k s.ray p v)/v^2 ≤
      (1-ell p/ell ρ)*(F (s.K v)/v^2) + (ell p/ell ρ)*(F (s.L v)/v^2) := by
  rw [s.k_mix,← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (F_convex (hs.K_pos hv) (hs.pos v hv) (ell_ratio hp))
    (sq_nonneg v)

theorem Row.Valid.R_int (hs : s.Valid X) : IntegrableOn s.ray.R (Ioi 0) :=
  (Integrable.sub hs.intK hs.intL).div_const (ell ρ)

theorem Row.Valid.good (hs : s.Valid X) (hp : p ∈ Icc ρ 1) : Good s.ray p := by
  refine ⟨⟨rho_pos.trans_le hp.1,hp.2⟩,fun _ hv => hs.R_nonneg hv,
    fun _ hv => hs.k_pos hp hv,fun _ hz => hs.profile.lift_pos s.lifted hz,hs.intK,
    Integrable.aestronglyMeasurable hs.R_int,?_,le_rfl,?_⟩
  · have hm : AEMeasurable (k s.ray p) (volume.restrict (Ioi 0)) :=
      (Integrable.aemeasurable hs.intK).sub
        ((Integrable.aemeasurable hs.R_int).const_mul (ell p))
    have hf : Measurable F := by unfold F; fun_prop
    refine Integrable.mono' (Integrable.add (Integrable.const_mul hs.intA (1-ell p/ell ρ))
      (Integrable.const_mul hs.intC (ell p/ell ρ))) ?_ ?_
    · exact ((hf.comp_aemeasurable hm).div (by fun_prop : Measurable (fun v : ℝ => v^2)).aemeasurable).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (F_nonneg (hs.k_pos hp hv)) (sq_nonneg v))]
      exact hs.majorant hp hv
  · apply integral_nonneg_of_ae
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_
    exact div_nonneg (hs.R_nonneg hv) (sq_nonneg _)

theorem Row.Valid.stopping (hs : s.Valid X) (hp : p ∈ Icc ρ 1) :
    Stopping.A s.ray p ≤ (1-ell p/ell ρ)*s.A + (ell p/ell ρ)*s.C := by
  have h := ell_ratio hp
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hs.chargeK (sub_nonneg.mpr h.2))
    (mul_le_mul_of_nonneg_left hs.chargeL h.1))
  unfold Stopping.A charge
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (Integrable.const_mul hs.intA _) (Integrable.const_mul hs.intC _)]
  exact setIntegral_mono_on (hs.good hp).A_int
    (Integrable.add (Integrable.const_mul hs.intA _) (Integrable.const_mul hs.intC _))
    measurableSet_Ioi (fun _ hv => hs.majorant hp hv)

end WeightedHilbert.Tab
