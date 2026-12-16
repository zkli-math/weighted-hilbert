import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import WeightedHilbert.RegularEntranceTail
import WeightedHilbert.RegularExact

/-!
# Paired moments and their tail errors

The difference of the two reflected exponents is formed before
multiplication by the coordinate and integration. The common leading
term cancels, giving an integrable first moment.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.RegularEntrance
open Regular

variable {n : ℕ} {m : Fin n → ℝ} {V : ℝ}

lemma pole_tail (k : ℕ) (hV : 0 < V) (a : ℝ) :
    IntegrableOn (fun x => a / x^(k+2)) (Ioi V) ∧
    (∫ x in Ioi V, a / x^(k+2)) = a / (((k:ℝ)+1) * V^(k+1)) := by
  have hk : -(↑(k+2 : ℕ) : ℝ) < -1 := by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) k)]
  have he : EqOn (fun x : ℝ => a / x^(k+2))
      (fun x => a * x ^ (-(↑(k+2 : ℕ) : ℝ))) (Ioi V) := by
    intro x hx
    dsimp
    rw [Real.rpow_neg (hV.trans hx).le, Real.rpow_natCast, div_eq_mul_inv]
  constructor
  · exact IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt hk hV).const_mul a)
      he.symm measurableSet_Ioi
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul, integral_Ioi_rpow_of_lt hk hV,
    show -(↑(k+2 : ℕ) : ℝ) + 1 = -(↑(k+1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg hV.le, Real.rpow_natCast]
  push_cast
  have h : 0 < (k : ℝ) + 1 := by positivity
  field_simp

lemma split_tail {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0)) (hV : 0 < V) :
    (∫ x in Ioi (0 : ℝ), f x) = (∫ x in Ioo (0 : ℝ) V, f x) + ∫ x in Ioi V, f x := by
  rw [← Ioi_diff_Ici, integral_diff measurableSet_Ici hi (fun x hx => hV.trans_le hx),
    integral_Ici_eq_integral_Ioi, sub_add_cancel]

def diff (m : Fin n → ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  x * (K m i.rev x - K m i x)

/-- The coefficient C_i of the alternative check. The zeroth coefficient B_i is
Regular.moment m i. -/
def linear (m : Fin n → ℝ) (i : Fin n) : ℝ :=
  2 * ∫ x in Ioi (0 : ℝ), diff m i x

lemma moment_rev (m : Fin n → ℝ) (i : Fin n) : moment m i.rev = moment m i := by
  simp only [moment, Fin.rev_rev, add_comm (K m i.rev _)]

lemma linear_rev (m : Fin n → ℝ) (i : Fin n) : linear m i.rev = -linear m i := by
  have h : diff m i.rev = fun v => -diff m i v := by
    funext v
    simp only [diff, Fin.rev_rev]
    ring
  rw [linear, linear, h, integral_neg, mul_neg]

lemma diff_bound (hm : ∀ i, 0 < m i) (href : ∀ i, m i.rev = m i)
    (i : Fin n) {x : ℝ} (hx : 0 < x) :
    ‖diff m i x‖ ≤ m i * (∑ j, m j) / x^3 := by
  obtain ⟨hl, hk, hu⟩ := tailK hm i hx
  have h := tailK hm i.rev hx
  rw [href] at h
  have h' : |K m i.rev x - K m i x| ≤ m i * (∑ j, m j) / x^4 := by
    rw [abs_le]
    constructor <;> linarith [h.1, h.2.1, h.2.2]
  rw [diff, Real.norm_eq_abs, abs_mul, abs_of_pos hx]
  exact (mul_le_mul_of_nonneg_left h' hx.le).trans_eq (by field_simp)

lemma diff_tail_int (hm : ∀ i, 0 < m i) (href : ∀ i, m i.rev = m i)
    (i : Fin n) (hV : 0 < V) : IntegrableOn (diff m i) (Ioi V) := by
  have h : Measurable (diff m i) := measurable_id.mul
    ((measurable_K _ _).sub (measurable_K _ _))
  refine Integrable.mono' (pole_tail 1 hV (m i * ∑ j, m j)).1 h.aestronglyMeasurable ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun _ hx => diff_bound hm href i (hV.trans hx)

lemma diff_int (hm : ∀ i, 0 < m i) (href : ∀ i, m i.rev = m i)
    (hi : ∀ i, IntegrableOn (K m i) (Ioi 0)) (i : Fin n) :
    IntegrableOn (diff m i) (Ioi 0) := by
  rw [← Ioo_union_Ici_eq_Ioi zero_lt_one]
  refine IntegrableOn.union ?_
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr (diff_tail_int hm href i zero_lt_one))
  have hu := (hi i.rev).mono_set (Ioo_subset_Ioi_self (b := (1 : ℝ)))
  have hv := (hi i).mono_set (Ioo_subset_Ioi_self (b := (1 : ℝ)))
  refine Integrable.bdd_mul' (g := fun v => K m i.rev v - K m i v)
    (f := fun v => v) (c := 1) (hu.sub hv) (by fun_prop) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_
  rw [Real.norm_eq_abs, abs_of_pos hx.1]
  exact hx.2.le

lemma linear_tail (hm : ∀ i, 0 < m i) (href : ∀ i, m i.rev = m i)
    (hi : ∀ i, IntegrableOn (K m i) (Ioi 0)) (i : Fin n) (hV : 0 < V) :
    |linear m i - 2 * (∫ v in Ioo (0 : ℝ) V, diff m i v)| ≤ m i * (∑ j, m j) / V^2 := by
  have h := norm_integral_le_integral_norm (μ := volume.restrict (Ioi V)) (diff m i)
  have h' := setIntegral_mono_on (Integrable.norm (diff_tail_int hm href i hV))
    (pole_tail 1 hV (m i * ∑ j, m j)).1 measurableSet_Ioi
    (fun x hx => diff_bound hm href i (hV.trans hx))
  rw [(pole_tail 1 hV (m i * ∑ j, m j)).2] at h'
  rw [linear, split_tail (diff_int hm href hi i) hV, mul_add, add_sub_cancel_left,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (h.trans h') (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  norm_num
  ring

lemma moment_tail (hm : ∀ i, 0 < m i) (href : ∀ i, m i.rev = m i)
    (hi : ∀ i, IntegrableOn (K m i) (Ioi 0)) (i : Fin n) (hV : 0 < V) :
    |moment m i - ((∫ v in Ioo (0 : ℝ) V, K m i v + K m i.rev v) + 2*m i/V)| ≤
      2 * m i * (∑ j, m j) / (3 * V^3) := by
  let f := fun v => K m i v + K m i.rev v
  have hf : IntegrableOn f (Ioi 0) := (hi i).add (hi i.rev)
  let g := fun v => f v - 2*m i/v^2
  have hg : IntegrableOn g (Ioi V) :=
    (hf.mono_set (Ioi_subset_Ioi hV.le)).sub (pole_tail 0 hV (2*m i)).1
  have h := norm_integral_le_integral_norm (μ := volume.restrict (Ioi V)) g
  have h' := setIntegral_mono_on (Integrable.norm hg)
    (pole_tail 2 hV (2*m i * (∑ j, m j))).1 measurableSet_Ioi (by
      intro x hx
      have ha := tailK hm i (hV.trans hx)
      have hb := tailK hm i.rev (hV.trans hx)
      rw [href] at hb
      dsimp only [g, f]
      rw [Real.norm_eq_abs, abs_le]
      norm_num
      rw [mul_div_assoc 2, mul_assoc 2, mul_div_assoc 2]
      constructor <;> linarith [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2,
        show 0 ≤ m i * (∑ j, m j) / x^4 from
          div_nonneg (mul_nonneg (hm i).le (mass_sum_pos hm i).le) (by positivity)])
  rw [(pole_tail 2 hV (2*m i * (∑ j, m j))).2] at h'
  have hh := h.trans h'
  dsimp only [g] at hh
  rw [integral_sub (hf.mono_set (Ioi_subset_Ioi hV.le)) (pole_tail 0 hV (2*m i)).1,
    (pole_tail 0 hV (2*m i)).2, Real.norm_eq_abs] at hh
  change |(∫ v in Ioi (0 : ℝ), f v) - ((∫ v in Ioo (0 : ℝ) V, f v) + 2*m i/V)| ≤ _
  rw [split_tail hf hV, add_sub_add_left_eq_sub]
  norm_num at hh
  exact hh

end WeightedHilbert.RegularEntrance
