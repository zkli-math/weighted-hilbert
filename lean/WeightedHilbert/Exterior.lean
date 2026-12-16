import WeightedHilbert.Foundation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The exterior integral

The tails of a pole can be integrated exactly. This proves strict
positivity of the exterior correction for every nonzero configuration.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace WeightedHilbert

private theorem right_unit_pole {a c : ℝ} (h : a < c) :
    IntegrableOn (fun y : ℝ => 1 / (y-a)^2) (Ici c) ∧
    (∫ y in Ici c, 1 / (y-a)^2) = 1/(c-a) := by
  have der : ∀ y ∈ Ici c,
      HasDerivAt (fun t : ℝ => -1 / (t-a)) (1 / (y-a)^2) y := by
    intro y hy
    have hne := sub_ne_zero.mpr (ne_of_gt (h.trans_le hy))
    simpa [Pi.div_def] using
      (hasDerivAt_const y (-1 : ℝ)).div ((hasDerivAt_id' y).sub_const a) hne
  have lim : Tendsto (fun y : ℝ => -1/(y-a)) atTop (𝓝 0) := by
    have t : Tendsto (fun y : ℝ => y-a) atTop atTop :=
      by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-a) tendsto_id
    simpa [div_eq_mul_inv, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp t).const_mul (-1 : ℝ)
  have pos : ∀ y ∈ Ioi c, 0 ≤ 1 / (y-a)^2 :=
    fun y _ => div_nonneg zero_le_one (sq_nonneg _)
  constructor
  · exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (integrableOn_Ioi_deriv_of_nonneg' der pos lim)
  · rw [integral_Ici_eq_integral_Ioi, integral_Ioi_of_hasDerivAt_of_nonneg' der pos lim]
    ring

theorem right_pole {a c : ℝ} (h : a < c) (m : ℝ) :
    IntegrableOn (fun y : ℝ => m / (y-a)^2) (Ici c) ∧
    (∫ y in Ici c, m / (y-a)^2) = m/(c-a) := by
  obtain ⟨hi, he⟩ := right_unit_pole h
  constructor
  · simpa only [← mul_div_assoc, mul_one] using hi.const_mul m
  · simpa only [integral_const_mul, ← mul_div_assoc, mul_one] using
      (integral_const_mul m (fun y : ℝ => 1 / (y-a)^2) (μ := volume.restrict (Ici c))).trans
        (congrArg (m * ·) he)

theorem left_pole {a c : ℝ} (h : c < a) (m : ℝ) :
    IntegrableOn (fun y : ℝ => m / (y-a)^2) (Iic c) ∧
    (∫ y in Iic c, m / (y-a)^2) = m/(a-c) := by
  obtain ⟨hi, he⟩ := right_pole (neg_lt_neg h) m
  have hf : (fun y : ℝ => m / (y-a)^2) ∘ Neg.neg =
      fun y : ℝ => m / (y- -a)^2 := by
    funext y
    change m / (-y-a)^2 = _
    rw [show -y - a = -(y- -a) by ring, neg_sq]
  constructor
  · apply (MeasurePreserving.integrableOn_comp_preimage
      (Measure.measurePreserving_neg volume) (Homeomorph.neg ℝ).measurableEmbedding).mp
    rw [hf]
    simpa only [show (Neg.neg : ℝ → ℝ) ⁻¹' Iic c = Ici (-c) by ext; simp] using hi
  · have hneg := integral_comp_neg_Ioi (-c) (fun y : ℝ => m / (y-a)^2)
    rw [neg_neg] at hneg
    rw [← hneg, ← integral_Ici_eq_integral_Ioi]
    change (∫ y in Ici (-c), ((fun z : ℝ => m / (z-a)^2) ∘ Neg.neg) y) = _
    rw [hf, he, show -c - -a = a - c by ring]

variable {ι : Type} [Fintype ι] {x b m : ι → ℝ}

theorem spanLength_pos [Nonempty ι] (h : Admissible x b) : 0 < spanLength x b := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have ne : (occupied x b).Nonempty :=
    ⟨x i, i, by simpa using h.pos i⟩
  exact ENNReal.toReal_pos ((occupied_open x b).measure_pos volume ne).ne'
    ((occupied_bounded x b).measure_lt_top.ne)

omit [Fintype ι] in
theorem outside_own_interval (x b : ι → ℝ) (i : ι) :
    (occupied x b)ᶜ ⊆ Iic (x i - b i) ∪ Ici (x i + b i) := by
  intro y hy
  by_cases hl : y ≤ x i - b i
  · exact Or.inl hl
  by_cases hr : x i + b i ≤ y
  · exact Or.inr hr
  exact (hy ⟨i, abs_lt.mpr ⟨by linarith, by linarith⟩⟩).elim

omit [Fintype ι] in
theorem pole_integrableOn_exterior (hb : Admissible x b) (m : ι → ℝ) (i : ι) :
    IntegrableOn (pole x m i) (occupied x b)ᶜ := by
  have l := (left_pole (sub_lt_self (x i) (hb.pos i)) (m i)).1
  have r := (right_pole (lt_add_of_pos_right (x i) (hb.pos i)) (m i)).1
  exact (integrableOn_union.mpr ⟨l,r⟩).mono_set (outside_own_interval x b i)

theorem density_integrableOn_exterior (hb : Admissible x b) (m : ι → ℝ) :
    IntegrableOn (density x m) (occupied x b)ᶜ :=
  integrable_finset_sum (f := pole x m) Finset.univ
    fun i _ => pole_integrableOn_exterior hb m i

theorem exterior_pos (hb : Admissible x b) (hm : ∀ i, 0 ≤ m i) (hp : ∃ i, 0 < m i) :
    0 < exterior x b m := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨a,ha⟩ := (occupied_bounded x b).bddAbove
  have xi : x i ≤ a := ha (show x i ∈ occupied x b from ⟨i, by simpa using hb.pos i⟩)
  have hs : Ici (a+1) ⊆ (occupied x b)ᶜ := by
    intro y hy hy'
    exact (show a < y from lt_of_lt_of_le (by linarith) hy).not_ge (ha hy')
  have lt : x i < a + 1 := by linarith
  have hD := density_integrableOn_exterior hb m
  obtain ⟨hint,he⟩ := right_pole lt (m i)
  calc
    0 < m i / (a + 1 - x i) := div_pos hi (sub_pos.mpr lt)
    _ = ∫ y in Ici (a+1), pole x m i y := he.symm
    _ ≤ ∫ y in Ici (a+1), density x m y := by
      refine setIntegral_mono_on hint (hD.mono_set hs) measurableSet_Ici ?_
      intro y _
      exact Finset.single_le_sum (f := fun j => pole x m j y)
        (fun j _ => div_nonneg (hm j) (sq_nonneg _)) (Finset.mem_univ i)
    _ ≤ exterior x b m := setIntegral_mono_set hD
      (Eventually.of_forall (density_nonneg x hm)) (Eventually.of_forall (fun _ => @hs _))


theorem exterior_nonneg (x b : ι → ℝ) (hm : ∀ i, 0 ≤ m i) : 0 ≤ exterior x b m :=
  integral_nonneg (density_nonneg x hm)

theorem exterior_eq_sum (hb : Admissible x b) (m : ι → ℝ) :
    exterior x b m = ∑ i, ∫ y in (occupied x b)ᶜ, pole x m i y :=
  integral_finset_sum (f := pole x m) Finset.univ fun i _ =>
    pole_integrableOn_exterior hb m i

theorem exterior_two_tails (hb : Admissible x b) {l r : ℝ}
    (hs : occupied x b = Ioo l r) (hl : ∀ i, l < x i) (hr : ∀ i, x i < r) (m : ι → ℝ) :
    exterior x b m = ∑ i, (m i / (x i - l) + m i / (r - x i)) := by
  have he : (occupied x b)ᶜ = Iic l ∪ Ici r := by
    ext y
    simp only [hs, mem_compl_iff, mem_Ioo, mem_union, mem_Iic, mem_Ici]
    constructor
    · exact fun hy => or_iff_not_imp_left.mpr fun h1 =>
        le_of_not_gt (fun h2 => hy ⟨lt_of_not_ge h1,h2⟩)
    · rintro (h|h) hh
      · exact hh.1.not_ge h
      · exact hh.2.not_ge h
  rw [exterior_eq_sum hb m, he]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hl₁,hl₂⟩ := left_pole (hl i) (m i)
  obtain ⟨hr₁,hr₂⟩ := right_pole (hr i) (m i)
  have hd : Disjoint (Iic l) (Ici r) := disjoint_left.mpr fun _ ha hb =>
    ((hl i).trans (hr i)).not_ge (le_trans hb ha)
  unfold pole
  rw [setIntegral_union hd measurableSet_Ici hl₁ hr₁]
  exact congrArg₂ (· + ·) hl₂ hr₂

theorem exterior_le (hb : Admissible x b) (hm : ∀ i, 0 ≤ m i) :
    exterior x b m ≤ 2 * weight b m := by
  rw [exterior_eq_sum hb m, weight, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hl,el⟩ := left_pole (sub_lt_self (x i) (hb.pos i)) (m i)
  obtain ⟨hr,er⟩ := right_pole (lt_add_of_pos_right (x i) (hb.pos i)) (m i)
  have hd : Disjoint (Iic (x i - b i)) (Ici (x i + b i)) := by
    refine disjoint_left.mpr fun y hy hz => ?_
    exact (show x i - b i < x i + b i by linarith [hb.pos i]).not_ge (le_trans hz hy)
  calc
    _ ≤ ∫ y in Iic (x i - b i) ∪ Ici (x i + b i), pole x m i y :=
      setIntegral_mono_set (integrableOn_union.mpr ⟨hl,hr⟩)
        (Eventually.of_forall fun y => div_nonneg (hm i) (sq_nonneg _))
        (Eventually.of_forall fun _ => @outside_own_interval ι x b i _)
    _ = _ := by
      unfold pole
      rw [setIntegral_union hd measurableSet_Ici hl hr]
      rw [el, er, sub_sub_cancel, add_sub_cancel_left, two_mul]

theorem exterior_unit :
    exterior (fun _ : Unit => 0) (fun _ => 1) (fun _ => 1) = 2 := by
  have hb : Admissible (fun _ : Unit => 0) (fun _ => 1) :=
    ⟨by simp, by simp⟩
  have hs : occupied (fun _ : Unit => 0) (fun _ => 1) = Ioo (-1) 1 := by
    ext y
    simp [occupied, abs_lt]
  rw [exterior_two_tails hb hs (by simp) (by simp)]
  norm_num


end WeightedHilbert

