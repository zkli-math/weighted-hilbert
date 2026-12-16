import WeightedHilbert.InsertionCopies

/-!
# The pointwise gain before integration

Outside the occupied set the exterior term equals the density. Inside it
we charge a constant d, the upper bound for the old density in units of the
cell level. For the original and enlarged configurations this charge is zero.
-/

noncomputable section
open Set MeasureTheory Metric
namespace WeightedHilbert.Insertion

variable {I J T : Type} [Fintype I] [Fintype J]

namespace Family

def balance (X : Family I) (d z : ℝ) : ℝ :=
  (occupied X.x X.b)ᶜ.indicator (density X.x X.m) z -
    (occupied X.x X.b).indicator (fun _ => d) z

theorem balance_in (X : Family I) (d : ℝ) {z : ℝ} (hz : z ∈ occupied X.x X.b) :
    X.balance d z = -d := by
  simp [balance, hz]

theorem balance_out (X : Family I) (d : ℝ) {z : ℝ} (hz : z ∉ occupied X.x X.b) :
    X.balance d z = density X.x X.m z := by
  simp [balance, hz]

theorem balance_nn (X : Family I) (z : ℝ) : 0 ≤ X.balance 0 z := by
  by_cases hz : z ∈ occupied X.x X.b
  · simp [X.balance_in _ hz]
  · rw [X.balance_out _ hz]
    exact density_nonneg X.x X.nn z

def score (X : Family I) (a q d z : ℝ) : ℝ :=
  entropy X.x X.m q z / (2 * Real.pi) + a * X.balance d z

end Family

namespace Cell

/-- The local gain from adding one copy, extended by zero outside its cell. -/
def contribution (p : Cell) (R : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  p.level * (closedBall 0 R).indicator f (p.pull z)

theorem contribution_in {p : Cell} {R z : ℝ} (hz : z ∈ p.region R) (f : ℝ → ℝ) :
    p.contribution R f z = p.level * f (p.pull z) := by
  rw [contribution, indicator_of_mem (p.mem_region.mp hz)]

theorem contribution_out {p : Cell} {R z : ℝ} (hz : z ∉ p.region R) (f : ℝ → ℝ) :
    p.contribution R f z = 0 := by
  rw [contribution, indicator_of_notMem (mt p.mem_region.mpr hz), mul_zero]

end Cell

namespace Packing

variable {X : Family I} {p : T → Cell} {R d : ℝ}
    (pack : Packing X R d p) (Y : Family J) (hy : occupied Y.x Y.b ⊆ closedBall 0 R)

include pack hy

omit [Fintype J] in
theorem disj_old (i : T) : Disjoint (occupied X.x X.b)
    (occupied ((p i).relocate Y).x ((p i).relocate Y).b) :=
  disjoint_compl_right.mono le_rfl
    (((p i).relocated_subset Y hy).trans (pack.outside i))

omit [Fintype J] in
theorem disj_new {i j : T} (h : i ≠ j) : Disjoint
    (occupied ((p i).relocate Y).x ((p i).relocate Y).b)
    (occupied ((p j).relocate Y).x ((p j).relocate Y).b) :=
  (pack.disj h).mono ((p i).relocated_subset Y hy) ((p j).relocated_subset Y hy)

/-- Insert all copies simultaneously, leaving the old radii unchanged. -/
def insertAll : Family (I ⊕ (T × J)) :=
  X.join (fun i => (p i).relocate Y) (pack.disj_old Y hy)
    (fun _ _ h => pack.disj_new Y hy h)

variable [Fintype T]

theorem weight_insertAll :
    weight (pack.insertAll Y hy).b (pack.insertAll Y hy).m =
      weight X.b X.m + ∑ i, (p i).scale * (p i).level * weight Y.b Y.m := by
  simp only [insertAll, Family.weight_join, Cell.weight_relocated]

omit [Fintype J] [Fintype T] in
theorem in_insertAll {z : ℝ} :
    z ∈ occupied (pack.insertAll Y hy).x (pack.insertAll Y hy).b ↔
      z ∈ occupied X.x X.b ∨ ∃ i, (p i).pull z ∈ occupied Y.x Y.b := by
  simp only [insertAll, Family.mem_join, Cell.mem_relocated]

theorem density_insertAll (z : ℝ) :
    density (pack.insertAll Y hy).x (pack.insertAll Y hy).m z =
      density X.x X.m z + ∑ i, (p i).level * density Y.x Y.m ((p i).pull z) := by
  simp only [insertAll, Family.density_join, Cell.density_relocated]

private theorem balance_local (i : T) {z : ℝ} (hz : z ∈ (p i).region R) :
    X.balance 0 z + (p i).level * Y.balance d ((p i).pull z) ≤
      (pack.insertAll Y hy).balance 0 z := by
  have hx : z ∉ occupied X.x X.b := pack.outside i hz
  rw [X.balance_out 0 hx]
  by_cases hw : (p i).pull z ∈ occupied Y.x Y.b
  · rw [Y.balance_in d hw]
    apply le_trans _ ((pack.insertAll Y hy).balance_nn z)
    rw [mul_neg, ← sub_eq_add_neg, sub_nonpos, mul_comm]
    exact (pack.bounds i z hz).2
  · have hn : z ∉ occupied (pack.insertAll Y hy).x (pack.insertAll Y hy).b := by
      rw [pack.in_insertAll Y hy]
      rintro (h | ⟨j, hj⟩)
      · exact hx h
      by_cases hji : j = i
      · exact hw (hji ▸ hj)
      · exact disjoint_left.mp (pack.disj hji) ((p j).mem_region.mpr (hy hj)) hz
    rw [Y.balance_out d hw, Family.balance_out _ _ hn, pack.density_insertAll Y hy]
    apply add_le_add_left
    exact Finset.single_le_sum (fun j _ => mul_nonneg (p j).level_pos.le
      (density_nonneg Y.x Y.nn ((p j).pull z))) (Finset.mem_univ i)

private theorem balance_remote {z : ℝ} (hz : ∀ i, z ∉ (p i).region R) :
    X.balance 0 z ≤ (pack.insertAll Y hy).balance 0 z := by
  by_cases hx : z ∈ occupied X.x X.b
  · rw [X.balance_in 0 hx, neg_zero]
    exact (pack.insertAll Y hy).balance_nn z
  · have hn : z ∉ occupied (pack.insertAll Y hy).x (pack.insertAll Y hy).b := by
      rw [pack.in_insertAll Y hy]
      rintro (h | ⟨j, hj⟩)
      · exact hx h
      · exact hz j ((p j).mem_region.mpr (hy hj))
    rw [X.balance_out _ hx, Family.balance_out _ _ hn, pack.density_insertAll Y hy]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
      mul_nonneg (p j).level_pos.le (density_nonneg Y.x Y.nn ((p j).pull z)))

private theorem entropy_remote (z : ℝ) :
    entropy X.x X.m 0 z ≤ entropy (pack.insertAll Y hy).x (pack.insertAll Y hy).m 0 z := by
  apply le_trans _ (X.entropy_join (fun i => (p i).relocate Y)
    (pack.disj_old Y hy) (fun _ _ h => pack.disj_new Y hy h) z)
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
    ((p j).relocate Y).entropy_nn (density_nonneg X.x X.nn z) z)

private theorem entropy_local (i : T) {z : ℝ} (hz : z ∈ (p i).region R) :
    entropy X.x X.m 0 z + (p i).level * entropy Y.x Y.m 1 ((p i).pull z) ≤
      entropy (pack.insertAll Y hy).x (pack.insertAll Y hy).m 0 z := by
  apply le_trans _ (X.entropy_join (fun i => (p i).relocate Y)
    (pack.disj_old Y hy) (fun _ _ h => pack.disj_new Y hy h) z)
  apply add_le_add_left
  rw [← (p i).entropy_relocated Y z]
  apply le_trans (((p i).relocate Y).entropy_mono (p i).level_pos.le (pack.bounds i z hz).1 z)
  exact Finset.single_le_sum (fun j _ =>
    ((p j).relocate Y).entropy_nn (density_nonneg X.x X.nn z) z) (Finset.mem_univ i)

/-- Pointwise lower bound for the gain in entropy plus the exterior term. -/
theorem score_insertAll {a : ℝ} (ha : 0 ≤ a) (z : ℝ) :
    X.score a 0 0 z + ∑ i, (p i).contribution R (Y.score a 1 d) z ≤
      (pack.insertAll Y hy).score a 0 0 z := by
  have hp : 0 ≤ 2 * Real.pi := by positivity
  by_cases hm : ∃ i, z ∈ (p i).region R
  · obtain ⟨i, hi⟩ := hm
    rw [Fintype.sum_eq_single i (fun j hj => Cell.contribution_out
      (disjoint_left.mp (pack.disj hj.symm) hi) _), Cell.contribution_in hi]
    unfold Family.score
    have he := div_le_div_of_nonneg_right (pack.entropy_local Y hy i hi) hp
    have hv := mul_le_mul_of_nonneg_left (pack.balance_local Y hy i hi) ha
    apply le_trans _ (add_le_add he hv)
    exact le_of_eq (by ring)
  · push Not at hm
    rw [Finset.sum_eq_zero (fun i _ => Cell.contribution_out (hm i) _), add_zero]
    exact add_le_add (div_le_div_of_nonneg_right (pack.entropy_remote Y hy z) hp)
      (mul_le_mul_of_nonneg_left (pack.balance_remote Y hy hm) ha)

end Packing

end WeightedHilbert.Insertion
