import WeightedHilbert.TabCost

/-!
# Passing costs in terms of the two endpoint integrals

There is no interpolation of the forward exponent. In the backward
integral the exponent is affine in ell(q). The identity itself holds
for every positive ratio, including the cut ratios below ρ.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Tab
open Strings Stopping

variable {t tb : Row} {X : Set ℝ} {y z q : ℝ}

theorem J_nonneg {s sb : Ray} {p : ℝ} (h : Good s p) (hb : Good sb q) (y : ℝ) :
    0 ≤ J s sb y q := by
  unfold J
  apply add_nonneg
  · apply integral_nonneg_of_ae
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_
    exact div_nonneg (h.K_pos hv).le (sq_nonneg _)
  · apply integral_nonneg_of_ae
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun v hv => ?_
    exact div_nonneg (hb.k_pos v hv.1).le (sq_nonneg _)

theorem B_one_nonneg {s sb : Ray} (h : Good s 1) (hb : Good sb 1) : 0 ≤ B s sb 1 1 :=
  add_nonneg (mul_nonneg zero_le_one (J_nonneg h hb 1))
    (mul_nonneg (by norm_num) (h.P_pos _ (by norm_num)).le)

private theorem Row.Valid.mix_backward (h : tb.Valid X) (hy : 0 < y) (q : ℝ) :
    backward (k tb.ray q) y =
      (1-ell q/ell ρ) * backward tb.K y + (ell q/ell ρ) * backward tb.L y := by
  have he : (fun v => k tb.ray q v / (1-y*v)^2) =
      fun v => (1-ell q/ell ρ)*(tb.K v/(1-y*v)^2) +
        (ell q/ell ρ)*(tb.L v/(1-y*v)^2) := by
    funext v
    rw [tb.k_mix,add_div,mul_div_assoc,mul_div_assoc]
  unfold backward
  rw [he,integral_add (Integrable.const_mul (backward_int h.intK hy) _)
    (Integrable.const_mul (backward_int h.intL hy) _),integral_const_mul,integral_const_mul]

theorem Row.Valid.J_eq (h : tb.Valid X) (t : Row) (hy : 0 < y) (q : ℝ) :
    J t.ray tb.ray y q =
      (1-ell q/ell ρ)*Tab.passing t.K tb.K y + (ell q/ell ρ)*Tab.passing t.K tb.L y := by
  change forward t.K y + backward (k tb.ray q) y =
    (1-ell q/ell ρ)*(forward t.K y + backward tb.K y) +
    (ell q/ell ρ)*(forward t.K y + backward tb.L y)
  rw [h.mix_backward hy]
  ring

theorem Row.Valid.target_eq (h : tb.Valid X) (t : Row) (hq : 0 < q) (hz : 0 < z) :
    t.target tb (q*z) z = B t.ray tb.ray (q*z) q := by
  have he : z - q*z = (q*z)*ell q := by
    unfold ell
    field_simp
  unfold Row.target upper B
  rw [h.J_eq t (mul_pos hq hz),he]
  ring

theorem Row.Valid.target_one (h : tb.Valid X) (t : Row) (hy : 0 < y) :
    t.target tb y y = B t.ray tb.ray y 1 := by
  simpa only [one_mul] using h.target_eq t zero_lt_one hy

theorem Row.Valid.target_first (h : tb.Valid X) (t : Row) (hq : 0 < q) :
    t.target tb q 1 = B t.ray tb.ray q q := by
  simpa only [mul_one] using h.target_eq t hq zero_lt_one

theorem Row.Valid.good_one {s : Row} (h : s.Valid X) : Good s.ray 1 :=
  h.good ⟨rho_lt_one.le,le_rfl⟩

theorem Row.Valid.target_nonneg (h : t.Valid X) (hb : tb.Valid X) :
    0 ≤ t.target tb 1 1 := by
  rw [hb.target_one _ zero_lt_one]
  exact B_one_nonneg h.good_one hb.good_one

end WeightedHilbert.Tab
