import WeightedHilbert.TwoCopies

/-!
# Separating two progressions

Only a lower bound on the exterior integral is needed. Choose a common
truncation in the coordinates of the two pieces, then place the resulting
bounded intervals disjointly. No estimate uniform in the number of copies
is needed in this step.
-/
noncomputable section
open Set MeasureTheory Metric Filter
namespace WeightedHilbert.Insertion

variable {I J : Type} [Fintype I] [Fintype J] {X : Family I} {Y : Family J}

def truncated (X : Family I) (R : ℝ) : ℝ := ∫ z in closedBall 0 R, X.balance 0 z

theorem truncated_limit (X : Family I) :
    Tendsto (truncated X) atTop (nhds (exterior X.x X.b X.m)) := by
  have he : (∫ z, X.balance 0 z) = exterior X.x X.b X.m := by
    rw [Family.integral_balance,zero_mul,sub_zero]
  rw [← he]
  exact (aecover_closedBall tendsto_id).integral_tendsto_of_countably_generated
    (X.integrable_balance 0)

theorem bounded_eventually (X : Family I) :
    ∀ᶠ R : ℝ in atTop, occupied X.x X.b ⊆ closedBall 0 R := by
  obtain ⟨a,ha⟩ := (isBounded_iff_subset_closedBall (0:ℝ)).mp (occupied_bounded X.x X.b)
  exact (eventually_ge_atTop a).mono fun _ h => ha.trans (closedBall_subset_closedBall h)

theorem two_intervals (P Q : Cell) {R : ℝ}
    (hx : occupied X.x X.b ⊆ closedBall 0 R) (hy : occupied Y.x Y.b ⊆ closedBall 0 R)
    (hs : Disjoint (P.region R) (Q.region R))
    (hd : Disjoint (occupied (P.relocate X).x (P.relocate X).b)
      (occupied (Q.relocate Y).x (Q.relocate Y).b)) :
    let Z := (P.relocate X).pair (Q.relocate Y) hd
    P.scale * P.level * truncated X R + Q.scale * Q.level * truncated Y R ≤
      exterior Z.x Z.b Z.m := by
  intro Z
  have h : P.contribution R (X.balance 0) + Q.contribution R (Y.balance 0) ≤ Z.balance 0 := by
    intro z
    simp only [Pi.add_apply]
    by_cases hm : z ∈ P.region R
    · have hn := disjoint_left.mp hs hm
      rw [P.lower_contribution X hm,Cell.contribution_out hn,add_zero]
      exact Family.pair_balance_left _ _ hd (fun h => hn (Q.relocated_subset Y hy h))
    rw [Cell.contribution_out hm,zero_add]
    by_cases hn : z ∈ Q.region R
    · rw [Q.lower_contribution Y hn]
      exact Family.pair_balance_right _ _ hd (fun h => hm (P.relocated_subset X hx h))
    rw [Cell.contribution_out hn]
    exact Z.balance_nn _
  have hi := P.integrable_contribution R (X.integrable_balance 0)
  have hj := Q.integrable_contribution R (Y.integrable_balance 0)
  have h₀ := integral_mono (hi.add hj) (Z.integrable_balance 0) h
  simp only [Pi.add_apply] at h₀
  rw [integral_add hi hj,Cell.integral_contribution,Cell.integral_contribution,
    Family.integral_balance,zero_mul,sub_zero] at h₀
  exact h₀

theorem distant_pair {u v r q b : ℝ} (hX : Pieces X u 0) (hY : Pieces Y 0 v)
    (hr : 0 < r) (hq : 0 < q)
    (hb : b < r * exterior X.x X.b X.m + q * exterior Y.x Y.b Y.m) :
    ∃ Z : Family (I ⊕ (Unit × J)), Pieces Z (r*u) (q*v) ∧
      b < exterior Z.x Z.b Z.m ∧
      spanLength Z.x Z.b = r * spanLength X.x X.b + q * spanLength Y.x Y.b ∧
      r * energy X.x X.m 1 + q * energy Y.x Y.m 1 ≤ energy Z.x Z.m 1 := by
  have ht : ∀ᶠ R in atTop, b < r * truncated X R + q * truncated Y R :=
    ((tendsto_const_nhds.mul (truncated_limit X)).add
      (tendsto_const_nhds.mul (truncated_limit Y))).eventually (lt_mem_nhds hb)
  obtain ⟨R,hv,hx,hy⟩ := (ht.and ((bounded_eventually X).and (bounded_eventually Y))).exists
  let P : Cell := ⟨0,r,1,hr,one_pos⟩
  let Q : Cell := ⟨r*R+q*R+1,q,1,hq,one_pos⟩
  have hs : Disjoint (P.region R) (Q.region R) := by
    refine disjoint_left.mpr fun z h₁ h₂ => ?_
    simp only [Cell.region,P,Q,mem_closedBall,Real.dist_eq,abs_le] at h₁ h₂
    linarith
  have hd := hs.mono (P.relocated_subset X hx) (Q.relocated_subset Y hy)
  let Z := (P.relocate X).pair (Q.relocate Y) hd
  refine ⟨Z,?_,hv.trans_le ?_,?_,?_⟩
  · have h₁ : Pieces (P.relocate X) (r*u) 0 := by
      simpa only [P,mul_one,mul_zero] using hX.relocate P
    have h₂ : Pieces (Q.relocate Y) 0 (q*v) := by
      simpa only [Q,mul_one,mul_zero] using hY.relocate Q
    exact Family.pair_pieces _ _ _ h₁ h₂
  · simpa only [show P.scale = r from rfl,show Q.scale = q from rfl,
      show P.level = 1 from rfl,show Q.level = 1 from rfl,mul_one]
      using two_intervals P Q hx hy hs hd
  · unfold Z
    rw [Family.pair_length,Cell.length_relocated,Cell.length_relocated]
  · have he := Family.pair_energy _ _ hd
    rw [P.energy_relocated X rfl,Q.energy_relocated Y rfl] at he
    exact he

end WeightedHilbert.Insertion
