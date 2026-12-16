import WeightedHilbert.RegularGridCells
import WeightedHilbert.RegularEntranceMoment

/-!
# The two tail estimates in Appendix C.3

The moving boundary term is kept separate from both integrals.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators
namespace WeightedHilbert.RegularGrid

open Stopping Regular

open RegularMoment (point)
variable {n : ℕ} {m : Fin n → ℝ}

def total (der : Bool) (m : Fin n → ℝ) (i : Fin n) (y : ℝ) : ℝ :=
  (∫ v in Ioi (0:ℝ), fullTerm der (K m i) y v) +
  ∫ v in Ioi (0:ℝ), cutTerm der (K m i.rev) y v

lemma total_J (m : Fin n → ℝ) (i : Fin n) (y : ℝ) :
    total false m i y = J₀ m i y := by
  rw [total, cutTerm, setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right Ioo_subset_Ioi_self, J₀]
  simp [fullTerm, kernel, fKer, edge, ← sub_eq_add_neg, mul_comm (K m _ _),
    div_eq_mul_inv]

lemma total_E (m : Fin n → ℝ) (i : Fin n) (y : ℝ) :
    total true m i y - 4 * edge y * K m i.rev (edge y) = E m i y := by
  rw [total, cutTerm, setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right Ioo_subset_Ioi_self, E, forwardG, backwardG]
  simp [fullTerm, kernel, mul_comm (K m _ _)]

def whole (der : Bool) (m : Fin n → ℝ) (i : Fin n) (y : ℝ) (k : ℕ) : ℝ :=
  cellSum der (K m i) y (point k) (point (k+1))

def inward (der : Bool) (m : Fin n → ℝ) (i : Fin n) (y : ℝ) (k : ℕ) : ℝ :=
  cutSum der (K m i) y (point k) (point (k+1))

def tailFactor (der : Bool) : ℝ := if der then 13 else 5

lemma tail_bound (hm : ∀ i, 0 < m i) (href : ∀ i, m i.rev = m i)
    (der : Bool) (i : Fin n) {y v : ℝ} (hy : 0 < y) (hv : 0 < v) :
    ‖fullTerm der (K m i) y v + cutTerm der (K m i.rev) y v‖ ≤
      tailFactor der * m i / v^2 := by
  have h1 : ‖fullTerm der (K m i) y v‖ ≤ m i / v^2 := by
    rw [fullTerm, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (K_pos hm i hv)]
    refine (mul_le_of_le_one_left (K_pos hm i hv).le ?_).trans (RegularEntrance.tailK hm i hv).2.2
    cases der
    · exact fKer_forward (mul_pos hy hv).le
    · exact gKer_forward (mul_pos hy hv).le
  have h2 : ‖cutTerm der (K m i.rev) y v‖ ≤ (tailFactor der - 1) * (m i / v^2) := by
    have hp : 0 ≤ tailFactor der - 1 := by cases der <;> norm_num [tailFactor]
    rw [cutTerm]
    by_cases h : v ∈ Ioo 0 (edge y)
    · rw [indicator_of_mem h, fullTerm, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (K_pos hm _ hv)]
      have hb : -(1/2) ≤ -y * v := by rw [neg_mul]; linarith [(edge_lt hy).mp h.2]
      have ht := (RegularEntrance.tailK hm i.rev hv).2.2
      rw [href] at ht
      refine mul_le_mul ?_ ht (K_pos hm _ hv).le hp
      cases der
      · simpa [tailFactor, kernel, show (5:ℝ) - 1 = 4 by norm_num] using fKer_backward hb
      · simpa [tailFactor, kernel, show (13:ℝ) - 1 = 12 by norm_num] using
          gKer_backward hb (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy.le) hv.le)
    rw [indicator_of_notMem h, norm_zero]
    exact mul_nonneg hp (div_nonneg (hm i).le (sq_nonneg _))
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

lemma grid_split {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    (∫ v in Ioi (0:ℝ), f v) =
      (∑ k ∈ Finset.range 608, ∫ v in Ioo (point k) (point (k+1)), f v) +
        ∫ v in Ioi ((2:ℝ)^18), f v := by
  rw [RegularMoment.grid_sum (hf.mono_set Ioo_subset_Ioi_self)]
  exact RegularEntrance.split_tail hf (by norm_num)


lemma pair_tail {f g : ℝ → ℝ} {A B V c : ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) (hv : 0 < V)
    (h1 : (∫ v in Ioi (0:ℝ), f v) = A + ∫ v in Ioi V, f v)
    (h2 : (∫ v in Ioi (0:ℝ), g v) = B + ∫ v in Ioi V, g v)
    (hb : ∀ v, 0 < v → ‖f v + g v‖ ≤ c/v^2) :
    |((∫ v in Ioi (0:ℝ), f v) + ∫ v in Ioi (0:ℝ), g v) - (A+B)| ≤ c/V := by
  have hi' : IntegrableOn (fun v => f v + g v) (Ioi 0) := hf.add hg
  have hx := (hi'.mono_set (Ioi_subset_Ioi hv.le))
  have hp := RegularEntrance.pole_tail 0 hv c
  have ht := setIntegral_mono_on (Integrable.norm hx) hp.1 measurableSet_Ioi
    (fun v h => hb v (hv.trans h))
  rw [hp.2] at ht
  simp only [Nat.cast_zero, zero_add, one_mul, pow_one] at ht
  have ht' := (norm_integral_le_integral_norm (μ := volume.restrict (Ioi V))
    (fun v => f v + g v)).trans ht
  rw [Real.norm_eq_abs, integral_add (hf.mono_set (Ioi_subset_Ioi hv.le))
    (hg.mono_set (Ioi_subset_Ioi hv.le))] at ht'
  rw [h1, h2, add_add_add_comm, add_sub_cancel_left]
  exact ht'

/-- Truncation error for either the ordinary or the differentiated kernel. -/
theorem total_tail (hm : ∀ i, 0 < m i) (href : ∀ i, m i.rev = m i)
    (hi : ∀ i, IntegrableOn (K m i) (Ioi 0)) (der : Bool) (i : Fin n)
    {y : ℝ} (hy : 0 < y) :
    |total der m i y - ((∑ k ∈ Finset.range 608, whole der m i y k) +
      ∑ k ∈ Finset.range 608, inward der m i.rev y k)| ≤ tailFactor der * m i / 2^18 := by
  let f := fullTerm der (K m i) y
  let g := cutTerm der (K m i.rev) y
  have hf : IntegrableOn f (Ioi 0) := full_int_pos (hi i) der hy
  have hg : IntegrableOn g (Ioi 0) := (cut_int (hi i.rev) der hy).integrableOn

  exact pair_tail hf hg (by norm_num : (0:ℝ) < 2^18) (grid_split hf)
    (grid_split hg) (fun _ hv => tail_bound hm href der i hy hv)

end WeightedHilbert.RegularGrid
