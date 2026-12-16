import WeightedHilbert.RegularGridTail
import WeightedHilbert.RegularChangesSmooth

/-!
# Lower bounds for the two savings integrals

Each weight can be taken to be zero except on complete cells of the reduction band.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators
namespace WeightedHilbert.RegularGrid

open Stopping Regular

open RegularMoment (point point_nonneg point_lt left right)
open RegularChanges Strings
variable {n : ℕ} {m : Fin n → ℝ} {u : Fin n → ℂ} {i : Fin n}

def momentCell (m : Fin n → ℝ) (i : Fin n) (k : ℕ) : ℝ :=
  left m i (point k) (point (k+1)) + right m i (point k) (point (k+1))

def reduceSum (m : Fin n → ℝ) (i : Fin n) (q : ℕ → ℝ) : ℝ :=
  5/2 * ∑ k ∈ Finset.range 608, q k * momentCell m i k

lemma weighted_lower (hK : IntegrableOn (K m i) (Ioi 0))
    {s : Set ℝ} {f : ℝ → ℝ} (hs : MeasurableSet s) (hf : IntegrableOn f s)
    (hn : ∀ v ∈ s, 0 ≤ f v) {q : ℕ → ℝ}
    (h : ∀ k < 608, ∀ v ∈ Ioo (point k) (point (k+1)),
      5/2 * q k * K m i v ≤ s.indicator f v) :
    reduceSum m i q ≤ ∫ v in s, f v := by
  have hd := (integrable_indicator_iff hs).mpr hf
  have hh : 0 ≤ᵐ[volume.restrict (univ : Set ℝ)] s.indicator f :=
    Eventually.of_forall fun v => indicator_nonneg hn v
  have hm := setIntegral_mono_set (s := Ioo (0:ℝ) (2^18)) (hd.integrableOn (s := univ)) hh
    (Eventually.of_forall (subset_univ (Ioo (0:ℝ) (2^18))))
  rw [setIntegral_univ, integral_indicator (μ := volume) hs, ← RegularMoment.grid_sum hd.integrableOn] at hm
  refine le_trans ?_ hm
  rw [reduceSum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun k hk => ?_)
  have hk' := Finset.mem_range.mp hk
  have hkI : IntegrableOn (K m i) (Ioo (point k) (point (k+1))) :=
    hK.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi (point_nonneg k)))
  rw [momentCell, RegularMoment.left_add_right hK (point_nonneg _) (point_lt hk'),
    ← mul_assoc, ← integral_const_mul]
  exact setIntegral_mono_on (hkI.const_mul _) hd.integrableOn measurableSet_Ioo (h k hk')

def InBand (k : ℕ) : Prop := Ioo (point k) (point (k+1)) ⊆ band

lemma saving_le (hmax : IsPhaseMax (grid n) 1 u) (hm : ∀ i, 0 < mass u i)
    (hi : i.val + 1 ≠ n) {q : ℕ → ℝ}
    (hq : ∀ k < 608, q k = 0 ∨ InBand k ∧ q k ≤ 1 / (max 1 (point (k+1)))^2) :
    reduceSum (mass u) i q ≤ ∫ v in Ioi (0:ℝ), R (mass u) i v / (max 1 v)^2 := by
  apply weighted_lower (K_int hmax hm _) measurableSet_Ioi (max_integrable (R_int hmax hm _))
    (fun v hv => div_nonneg (R_nonneg hm _ _ hv) (sq_nonneg _))
  intro k hk v hv
  have hp := lt_of_le_of_lt (point_nonneg _) hv.1
  rw [indicator_of_mem (show v ∈ Ioi (0:ℝ) from hp)]
  rcases hq k hk with h|⟨hb,hq⟩
  · rw [h, mul_zero, zero_mul]
    exact div_nonneg (R_nonneg hm _ _ hp) (sq_nonneg _)
  have hw := hq.trans (one_div_le_one_div_of_le
    (by positivity : 0 < (max 1 v)^2)
    (pow_le_pow_left₀ (by positivity) (max_le_max le_rfl hv.2.le) 2))
  rw [R, if_neg hi, indicator_of_mem (hb hv)]
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 5/2))
    (K_pos hm i hp).le
  exact ht.trans_eq (by ring)

lemma saving_back_le (hmax : IsPhaseMax (grid n) 1 u) (hm : ∀ i, 0 < mass u i)
    (hi : i.val + 1 ≠ n) {l r y : ℝ} (hy : 0 < y) (hyr : y ∈ Icc l r)
    {q : ℕ → ℝ} (hq : ∀ k < 608, q k = 0 ∨
      InBand k ∧ r * point (k+1) ≤ 1/2 ∧ q k ≤ 1 / (1-η*l*point k)^2) :
    reduceSum (mass u) i q ≤
      ∫ v in Ioo (0:ℝ) (edge y), R (mass u) i v / (1-η*y*v)^2 := by
  have hη : 0 < η := by norm_num [η]
  have he : η*y ≤ y := mul_le_of_le_one_left hy.le (by norm_num [η])
  have hs : Ioo 0 (edge y) ⊆ Ioo 0 (1/(2*(η*y))) :=
    Ioo_subset_Ioo le_rfl (one_div_le_one_div_of_le (by positivity) (by linarith))
  apply weighted_lower (K_int hmax hm _) measurableSet_Ioo
    ((backward_int (R_int hmax hm _) (mul_pos hη hy)).mono_set hs)
    (fun v hv => div_nonneg (R_nonneg hm _ _ hv.1) (sq_nonneg _))
  intro k hk v hv
  have hp := lt_of_le_of_lt (point_nonneg _) hv.1
  rcases hq k hk with h|⟨hb,hr,hq⟩
  · rw [h, mul_zero, zero_mul]
    exact indicator_nonneg (fun v hv => div_nonneg (R_nonneg hm _ _ hv.1) (sq_nonneg _)) v
  have ht : y*v < 1/2 := (mul_lt_mul_of_pos_left hv.2 hy).trans_le
    ((mul_le_mul_of_nonneg_right hyr.2 (point_nonneg _)).trans hr)
  have hf : 0 < 1 - η*y*v := by linarith [mul_le_mul_of_nonneg_right he hp.le]
  have hu : η*l*point k ≤ η*y*v :=
    mul_le_mul (mul_le_mul_of_nonneg_left hyr.1 hη.le) hv.1.le (point_nonneg _) (by positivity)
  have hw := hq.trans (one_div_le_one_div_of_le (pow_pos hf 2)
    (pow_le_pow_left₀ hf.le (sub_le_sub_left hu 1) 2))
  rw [indicator_of_mem (show v ∈ Ioo 0 (edge y) from ⟨hp,(edge_lt hy).mpr ht⟩),
    R, if_neg hi, indicator_of_mem (hb hv)]
  have hs' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 5/2))
    (K_pos hm i hp).le
  exact hs'.trans_eq (by ring)

end WeightedHilbert.RegularGrid
