import WeightedHilbert.RateInsertGain

/-!
# The upper bound for the exterior contribution

A copy contributes its entire exterior integral, less the old density
lost on the new occupied set. On that set the old density is at least
the level used to rescale the copy. Using the full line in this upper
bound avoids any estimate on interactions between the inserted copies.
-/
noncomputable section
namespace WeightedHilbert.Rate.Insert
open Insertion Set Metric MeasureTheory

variable {X Y : State} {H d : ℝ} {T : Type} [Fintype T] {p : T → Cell}

def fullBalance (Y : State) (q : Cell) (z : ℝ) : ℝ :=
  q.level * Y.family.balance 1 (q.pull z)

lemma fullBalance_nn (q : Cell) {z : ℝ} (hz : q.pull z ∉ occupied Y.family.x Y.family.b) :
    0 ≤ fullBalance Y q z := by
  rw [fullBalance, Y.family.balance_out _ hz]
  exact mul_nonneg q.level_pos.le (density_nonneg _ Y.family.nn _)

lemma fullBalance_integrable (Y : State) (q : Cell) : Integrable (fullBalance Y q) :=
  (((Y.family.integrable_balance 1).comp_div q.scale_pos.ne').comp_sub_right
    q.center).const_mul q.level

lemma fullBalance_integral (Y : State) (q : Cell) :
    (∫ z, fullBalance Y q z) =
      q.scale * q.level * (Y.V - spanLength Y.family.x Y.family.b) := by
  unfold fullBalance Cell.pull
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun z => Y.family.balance 1 (z / q.scale)) q.center,
    Measure.integral_comp_div (Y.family.balance 1) q.scale, abs_of_pos q.scale_pos,
    smul_eq_mul, Y.family.integral_balance, State.V]
  ring

variable (pack : Packing X.family H d p)
    (hy : occupied Y.family.x Y.family.b ⊆ closedBall 0 H)

lemma balance_upper (z : ℝ) :
    (enlarged pack hy).family.balance 0 z ≤
      X.family.balance 0 z + ∑ i, fullBalance Y (p i) z := by
  classical
  by_cases hnew : ∃ i, (p i).pull z ∈ occupied Y.family.x Y.family.b
  · obtain ⟨i,hi⟩ := hnew
    have hr := (p i).mem_region.mpr (hy hi)
    have hz := pack.outside i hr
    have hm : z ∈ occupied (enlarged pack hy).family.x (enlarged pack hy).family.b :=
      (pack.in_insertAll Y.family hy).mpr (Or.inr ⟨i,hi⟩)
    have hsum : -(p i).level ≤ ∑ j, fullBalance Y (p j) z := by
      calc
        _ = ∑ j, if j = i then -(p i).level else 0 := by simp
        _ ≤ _ := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with hji
          · subst j
            rw [fullBalance, Y.family.balance_in 1 hi]
            simp
          apply fullBalance_nn
          intro hj
          exact disjoint_left.mp (pack.disj (Ne.symm hji)) hr ((p j).mem_region.mpr (hy hj))
    rw [Family.balance_in _ _ hm, neg_zero, X.family.balance_out _ hz]
    linarith only [hsum, (pack.bounds i z hr).1]
  push Not at hnew
  by_cases hx : z ∈ occupied X.family.x X.family.b
  · have hm : z ∈ occupied (enlarged pack hy).family.x (enlarged pack hy).family.b :=
      (pack.in_insertAll Y.family hy).mpr (Or.inl hx)
    rw [Family.balance_in _ _ hm, neg_zero]
    exact add_nonneg (X.family.balance_nn _)
      (Finset.sum_nonneg fun j _ => fullBalance_nn _ (hnew j))
  have hm : z ∉ occupied (enlarged pack hy).family.x (enlarged pack hy).family.b := by
    intro h
    rcases (pack.in_insertAll Y.family hy).mp h with h|⟨i,hi⟩
    · exact hx h
    exact hnew i hi
  rw [Family.balance_out _ _ hm, X.family.balance_out _ hx]
  unfold enlarged
  rw [pack.density_insertAll Y.family hy]
  apply add_le_add le_rfl
  exact Finset.sum_le_sum fun i _ => by rw [fullBalance,Y.family.balance_out _ (hnew i)]

theorem exterior_upper :
    (enlarged pack hy).V - X.V ≤ factor p * (Y.V - spanLength Y.family.x Y.family.b) := by
  have hi : ∀ i ∈ Finset.univ, Integrable (fullBalance Y (p i)) :=
    fun _ _ => fullBalance_integrable _ _
  have h := integral_mono ((enlarged pack hy).family.integrable_balance 0)
    ((X.family.integrable_balance 0).add (integrable_finset_sum Finset.univ hi))
    (balance_upper pack hy)
  change (∫ z, (enlarged pack hy).family.balance 0 z) ≤
    ∫ z, X.family.balance 0 z + ∑ i, fullBalance Y (p i) z at h
  rw [integral_add (X.family.integrable_balance 0) (integrable_finset_sum Finset.univ hi),
    integral_finset_sum Finset.univ hi, Family.integral_balance, X.family.integral_balance,
    zero_mul,zero_mul,sub_zero,sub_zero] at h
  apply sub_le_iff_le_add'.mpr
  simpa only [factor,Finset.sum_mul,fullBalance_integral,State.V] using h

end WeightedHilbert.Rate.Insert
