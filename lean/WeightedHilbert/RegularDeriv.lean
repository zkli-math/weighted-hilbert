import WeightedHilbert.RegularDerivCutoff
import WeightedHilbert.RegularEntranceTail

/-!
# The derivative of a regular passing cost

Appendix C.3. The points where the moving endpoint sweeps over a jump
of the profile belong to an explicit finite set of reciprocals.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators
namespace WeightedHilbert.RegularGrid

open Stopping Regular

variable {n : ℕ}

lemma K_continuousAt {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {i : Fin n} {v : ℝ} (hv : 0 < v) (h : ∀ j, grid n i + 2*v ≠ grid n j) :
    ContinuousAt (K m i) v := by
  let H := fun j w => if grid n j < grid n i ∨ grid n i + 2*w < grid n j then
    pole (grid n) m j (grid n i + w) else 0
  have hp (j : Fin n) : 0 ≤ H j v := by
    unfold H
    split_ifs
    · exact div_nonneg (hm j).le (sq_nonneg _)
    · exact le_rfl
  have hc (j : Fin n) : ContinuousAt (H j) v := by
    have he : Tendsto (fun w => grid n i + 2*w) (𝓝 v) (𝓝 (grid n i + 2*v)) :=
      (show Continuous (fun w => grid n i + 2*w) by fun_prop).tendsto v
    by_cases hb : grid n j < grid n i ∨ grid n i + 2*v < grid n j
    · have hn : grid n i + v - grid n j ≠ 0 := by rcases hb with h'|h' <;> linarith
      have hc' : ContinuousAt (fun w => pole (grid n) m j (grid n i + w)) v := by
        unfold pole
        fun_prop (disch := exact pow_ne_zero 2 hn)
      apply hc'.congr
      have he' : ∀ᶠ w in 𝓝 v, grid n j < grid n i ∨ grid n i + 2*w < grid n j := by
        rcases hb with h'|h'
        · exact Eventually.of_forall fun _ => .inl h'
        · exact (he.eventually_lt tendsto_const_nhds h').mono (fun _ hw => .inr hw)
      filter_upwards [he'] with w hw
      exact (if_pos hw).symm
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      have h' : grid n j < grid n i + 2*v :=
        lt_of_le_of_ne (le_of_not_gt (fun h' => hb (.inr h'))) (Ne.symm (h j))
      filter_upwards [tendsto_const_nhds.eventually_lt he h'] with w hw
      exact (if_neg (fun e => hb (e.imp_right (fun h₀ => (not_lt_of_ge hw.le h₀).elim)))).symm
  have hs : ContinuousAt (fun w => ∑ j, H j w) v :=
    tendsto_finset_sum _ (fun j _ => (hc j).tendsto)
  have hb : 0 < 1 + ∑ j, H j v :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => hp j)
  have hh : ContinuousAt (fun w => m i / w^2) v := by fun_prop (disch := positivity)
  apply ContinuousAt.log (continuousAt_const.add (hh.div
    (continuousAt_const.add hs) hb.ne'))
  change 1 + m i / v ^ 2 / (1 + ∑ j, H j v) ≠ 0
  have hmi := hm i
  positivity

/-- A grid-independent exceptional set sufficient for the moving endpoint. -/
def breaks (n : ℕ) : Finset ℝ :=
  Finset.univ.image (fun p : Fin n × Fin n => 1 / (grid n p.2 - grid n p.1))

lemma edge_continuous {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (i : Fin n) {y : ℝ} (hy : 0 < y) (h : y ∉ breaks n) :
    ContinuousAt (K m i) (edge y) := by
  apply K_continuousAt hm (edge_pos hy)
  intro j he
  apply h
  refine Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, ?_⟩
  change 1 / (grid n j - grid n i) = y
  have hj : grid n j - grid n i = 1 / y := by
    rw [← he, add_sub_cancel_left, edge]
    field_simp
  rw [hj, one_div, one_div, inv_inv]

def forwardG (K : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ v in Ioi (0:ℝ), K v * gKer (y*v)

/-- The signed contribution from the moving endpoint is included in this definition. -/
def E (m : Fin n → ℝ) (i : Fin n) (y : ℝ) : ℝ :=
  forwardG (K m i) y + backwardG (K m i.rev) y - 4 * edge y * K m i.rev (edge y)

theorem yJ_deriv {u : Fin n → ℂ} (hmax : IsPhaseMax (grid n) 1 u)
    (hm : ∀ i, 0 < mass u i) (i : Fin n) {y : ℝ} (hy : 0 < y) (h : y ∉ breaks n) :
    HasDerivAt (fun t => t * J₀ (mass u) i t) (E (mass u) i y) y := by
  have hf := (forward_D (measurable_K _ _) (K_int hmax hm i) hy).2
  have hb := backward_D (measurable_K _ _) (K_int hmax hm i.rev) hy
    (edge_continuous hm i.rev hy h)
  rw [E, add_sub_assoc]
  apply (hf.fun_add hb).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => mul_add t _ _

lemma boundary_bound {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (i : Fin n)
    {y : ℝ} (hy : 0 < y) :
    |4 * edge y * K m i (edge y)| ≤ 8 * m i * y := by
  have hv := edge_pos hy
  rw [abs_of_pos (mul_pos (by positivity) (K_pos hm i hv))]
  apply (mul_le_mul_of_nonneg_left (RegularEntrance.tailK hm i hv).2.2
    (by positivity : 0 ≤ 4 * edge y)).trans_eq
  unfold edge
  field_simp
  ring

end WeightedHilbert.RegularGrid
