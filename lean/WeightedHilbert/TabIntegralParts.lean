import WeightedHilbert.TabIntegralBase
import WeightedHilbert.WarmupBounds
import WeightedHilbert.WarmupConvex

/-!
# Separate forward and backward integrals on disjoint pieces

The two parts of the passing cost in Appendix D.3 use exponents from
different rows. We therefore keep the two estimates separate.
-/
noncomputable section
open MeasureTheory Set Real
namespace WeightedHilbert.Tab
open Stopping Warmup
namespace IntCheck

/-- An estimate on a single measurable part of the positive half-line. -/
structure Part (f : ℝ → ℝ) (s : Set ℝ) (a : ℝ) (p m : ℝ → ℝ) : Prop where
  sub : s ⊆ Ioi 0
  pos : ∀ v ∈ s, 0 < f v
  mass : IntegrableOn f s
  int : IntegrableOn (cost f) s
  A : (∫ v in s, cost f v) ≤ a
  plus : ∀ y ∈ Ioc (0:ℝ) 1, (∫ v in s, f v * posWeight y v) ≤ p y
  minus : ∀ y ∈ Ioc (0:ℝ) 1, (∫ v in s, f v * negWeight y v) ≤ m y

variable {f g p m p' m' : ℝ → ℝ} {s : Set ℝ} {a a' l r : ℝ}

lemma Part.congr (h : Part f s a p m) (hs : MeasurableSet s) (he : EqOn g f s) :
    Part g s a p m := by
  have he' : EqOn (cost g) (cost f) s := by
    intro v hv
    rw [cost, cost, he hv]
  have he'' (u : ℝ → ℝ) : (∫ v in s, g v * u v) = ∫ v in s, f v * u v :=
    setIntegral_congr_fun hs fun v hv => by rw [he hv]
  exact ⟨h.sub, fun v hv => by rw [he hv]; exact h.pos v hv,
    (integrableOn_congr_fun he hs).mpr h.mass,
    (integrableOn_congr_fun he' hs).mpr h.int,
    (setIntegral_congr_fun hs he').trans_le h.A,
    fun y hy => (he'' _).trans_le (h.plus y hy),
    fun y hy => (he'' _).trans_le (h.minus y hy)⟩

lemma Part.join (h : Part f (Ioc l r) a p m) (h' : Part g (Ioi r) a' p' m')
    (hlr : l ≤ r) :
    Part (Warmup.join r f g) (Ioi l) (a+a') (fun y => p y+p' y) (fun y => m y+m' y) := by
  have H : Part (Warmup.join r f g) (Ioc l r) a p m :=
    h.congr measurableSet_Ioc fun v hv => if_pos hv.2
  have H' : Part (Warmup.join r f g) (Ioi r) a' p' m' :=
    h'.congr measurableSet_Ioi fun v hv => if_neg (not_le.mpr hv)
  have hd : Disjoint (Ioc l r) (Ioi r) := Ioc_disjoint_Ioi le_rfl
  rw [← Ioc_union_Ioi_eq_Ioi hlr]
  refine ⟨union_subset H.sub H'.sub, fun v hv => hv.elim (H.pos v) (H'.pos v),
    H.mass.union H'.mass, H.int.union H'.int, ?_, ?_, ?_⟩
  · rw [setIntegral_union hd measurableSet_Ioi H.int H'.int]
    exact add_le_add H.A H'.A
  · intro y hy
    rw [setIntegral_union hd measurableSet_Ioi
      (weighted_int measurableSet_Ioc H.mass (posWeight_meas y)
        (fun _ hv => posWeight_bounds hy.1 (H.sub hv)))
      (weighted_int measurableSet_Ioi H'.mass (posWeight_meas y)
        (fun _ hv => posWeight_bounds hy.1 (H'.sub hv)))]
    exact add_le_add (H.plus y hy) (H'.plus y hy)
  · intro y hy
    rw [setIntegral_union hd measurableSet_Ioi
      (weighted_int measurableSet_Ioc H.mass (negWeight_meas y)
        (fun _ _ => negWeight_bounds hy.1))
      (weighted_int measurableSet_Ioi H'.mass (negWeight_meas y)
        (fun _ _ => negWeight_bounds hy.1))]
    exact add_le_add (H.minus y hy) (H'.minus y hy)

lemma Part.passing_le (h : Part f (Ioi 0) a p m) (h' : Part g (Ioi 0) a' p' m')
    {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) : passing f g y ≤ p y + m' y := by
  have he (v : ℝ) : g v * negWeight y v =
      (Iic (1 / (2*y))).indicator (fun t => g t / (1-y*t)^2) v := by
    by_cases hv : v ∈ Iic (1 / (2*y))
    · rw [negWeight, indicator_of_mem hv, indicator_of_mem hv, mul_one_div]
    · rw [negWeight, indicator_of_notMem hv, indicator_of_notMem hv, mul_zero]
  have hj := add_le_add (h.plus y hy) (h'.minus y hy)
  simp only [he, posWeight, mul_one_div, setIntegral_indicator measurableSet_Iic,
    Ioi_inter_Iic, integral_Ioc_eq_integral_Ioo] at hj
  exact hj

lemma step_part {k : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hk : 0 < k) :
    Part (fun _ => k) (Ioc l r) (F k * (1/l - 1/r))
      (fun y => k * whole l r y) (fun y => k * backwardStep l r y) := by
  obtain ⟨h₁,h₂⟩ := inverse_square_step hl hlr
  have he : cost (fun _ => k) = fun v => F k * (1/v^2) := by
    ext v
    rw [cost, ← mul_div_assoc, mul_one]
  refine ⟨fun v hv => hl.trans hv.1, fun _ _ => hk,
    integrableOn_const measure_Ioc_lt_top.ne, ?_, ?_, ?_, ?_⟩
  · rw [he]
    exact h₁.const_mul _
  · rw [he, integral_const_mul, h₂]
  · intro y hy
    have hh (v : ℝ) (hv : v ∈ Icc l r) : 0 < 1 + y*v := by
      have hv' := hl.trans_le hv.1
      have hy' := hy.1
      positivity
    rw [integral_const_mul, ← integrate_weight hlr hh]
    exact le_rfl
  · intro y hy
    rw [integral_const_mul, integrate_negative hlr hy.1]

lemma F_pos {k : ℝ} (hk : 0 < k) : 0 < F k := by
  have hp := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hk)
  exact neg_pos.mpr (Real.log_neg (sub_pos.mpr hp) (sub_lt_self _ (Real.exp_pos _)))

lemma tail_part {b u w : ℝ} (hs : MeasurableSet s) (hs' : s ⊆ Ioi 0)
    (hf : IntegrableOn f s) (hp : ∀ v ∈ s, 0 < f v) (hu : IntegrableOn g s)
    (hc : Measurable (cost f)) (hm : ∀ v ∈ s, cost f v ≤ g v)
    (hb : (∫ v in s, f v) = b) (ha : (∫ v in s, g v) = a)
    (he : ∀ y ∈ Ioc (0:ℝ) 1, ∀ v ∈ s, negWeight y v ≤ w)
    (hw : w * b = u) :
    Part f s a (fun _ => b) (fun _ => u) := by
  have hk : IntegrableOn (cost f) s := by
    refine Integrable.mono' hu hc.aestronglyMeasurable
      (ae_restrict_of_forall_mem hs fun v hv => ?_)
    have hn : 0 ≤ cost f v := div_nonneg (F_pos (hp v hv)).le (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact hm v hv
  refine ⟨hs',hp,hf,hk,(setIntegral_mono_on hk hu hs hm).trans_eq ha,?_,?_⟩
  · intro y hy
    have hj := weighted_int hs hf (posWeight_meas y) (fun _ hv => posWeight_bounds hy.1 (hs' hv))
    exact (setIntegral_mono_on hj hf hs fun v hv =>
      mul_le_of_le_one_right (hp v hv).le (posWeight_bounds hy.1 (hs' hv)).2).trans_eq hb
  · intro y hy
    have hj := weighted_int hs hf (negWeight_meas y) (fun _ _ => negWeight_bounds hy.1)
    have hi : IntegrableOn (fun v => w * f v) s := hf.const_mul w
    apply (setIntegral_mono_on hj hi hs (fun v hv => ?_)).trans
    · rw [integral_const_mul, hb, hw]
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (he y hy v hv) (hp v hv).le

end IntCheck
end WeightedHilbert.Tab
