import WeightedHilbert.TabData

/-!
# The one-sided modification and the common scale

The weighted profile stays constant on the short interval raised at
label one. Across the jump the value on the right can only be smaller.
-/
noncomputable section
open Set
namespace WeightedHilbert.Tab
open Strings Stopping

theorem D₀_pos : 0 < D₀ := by norm_num [D₀]
theorem T₀_pos : 0 < T₀ := by norm_num [T₀]

variable {X : Set ℝ} {P : ℝ → ℝ} {s : Row} {E : Ends} {j : Label} {κ : ℝ}

theorem Profile.bound (h : Profile X P) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    (1-z)*P z ≤ D₀ := by
  simpa [h.origin] using h.mono 0 z le_rfl hz.1 hz.2

theorem Profile.le_lift (h : Profile X P) (b : Bool) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    P z ≤ liftP b P z := by
  unfold liftP
  split
  · next e =>
      rw [le_div_iff₀ (by linarith only [e.2.2] : 0 < 1-z),mul_comm]
      exact h.bound hz
  · exact le_rfl

theorem Profile.lift_pos (h : Profile X P) (b : Bool) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    0 < liftP b P z := (h.pos z hz).trans_le (h.le_lift b hz)

theorem Profile.lift_mono (h : Profile X P) (b : Bool) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    (1-y)*liftP b P y ≤ (1-x)*liftP b P x := by
  by_cases he : b = true ∧ y ∈ Icc (0:ℝ) (1/1000)
  · have hf : b = true ∧ x ∈ Icc (0:ℝ) (1/1000) :=
      ⟨he.1,hx,hxy.trans he.2.2⟩
    rw [liftP,if_pos he,liftP,if_pos hf,
      mul_div_cancel₀ _ (by linarith only [he.2.2] : 1-y ≠ 0),
      mul_div_cancel₀ _ (by linarith only [hf.2.2] : 1-x ≠ 0)]
  rw [liftP,if_neg he]
  exact (h.mono _ _ hx hxy hy).trans (mul_le_mul_of_nonneg_left
    (h.le_lift b ⟨hx,hxy.trans hy⟩) (sub_nonneg.mpr (hxy.trans hy)))

theorem Row.Valid.slope (h : s.Valid X) : Slope s.ray := by
  intro x y hx hxy hy
  change _ ≤ 0 * _
  rw [zero_mul,sub_nonpos]
  exact h.profile.lift_mono s.lifted hx hxy hy

theorem Row.one_charge (s : Row) : Stopping.A s.ray 1 = charge s.K := by
  simp [Stopping.A,k,ell,charge,Row.ray]

theorem EndRow.outward (e : EndRow E j s) (h : s.Valid X) :
    Outward (liftEnds E) j s.ray := by
  refine ⟨?_,rfl,?_,?_⟩
  · ext v
    simp [Row.ray,e.equal]
  · intro z hz
    simp [Row.ray,liftEnds,liftP,e.lifted,e.profile z hz]
  · rw [s.one_charge]
    exact e.reserve.trans (sub_le_sub_left h.chargeK _)

/-- Common scaling of the reserves and the boundary values. -/
def scaleEnds (κ : ℝ) (E : Ends) : Ends where
  M j := κ*E.M j
  Z j z := κ*E.Z j z

theorem EndValid.common (h : EndValid E X) (hκ : 1 ≤ κ) :
    Common (scaleEnds κ (liftEnds E)) (κ*D₀) := by
  refine ⟨mul_pos (zero_lt_one.trans_le hκ) D₀_pos,?_,?_⟩
  · exact congrArg (κ * ·) h.M0
  · intro z hz
    simp [scaleEnds,liftEnds,liftP,h.Z0 z hz]

theorem EndValid.le_scaled (h : EndValid E X) (hκ : 1 ≤ κ) (a : Label)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    E.Z a z ≤ (scaleEnds κ (liftEnds E)).Z a z := by
  apply ((h.profile a).le_lift (decide (a=1)) hz).trans
  exact le_mul_of_one_le_left ((h.profile a).lift_pos _ hz).le hκ

end WeightedHilbert.Tab
