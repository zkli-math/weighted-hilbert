import WeightedHilbert.RateInsertPacking

/-!
# The lower bounds after insertion

The entropy inequality is the constant coefficient of the simultaneous
score inequality. The exterior inequality follows by comparison of its
linear coefficients. Both use the same packing for every nonnegative
multiplier, so this comparison involves no change of configuration.
-/
noncomputable section
namespace WeightedHilbert.Rate.Insert
open Insertion Set Metric MeasureTheory

variable {X Y : State} {H d a μ : ℝ} {T : Type} [Fintype T] {p : T → Cell}

def windowV (Y : State) (H : ℝ) : ℝ :=
  ∫ z in closedBall 0 H, Y.family.balance 0 z

def windowE (Y : State) (H : ℝ) : ℝ :=
  (∫ z in closedBall 0 H, entropy Y.family.x Y.family.m 1 z) / (2 * Real.pi)

lemma windowV_nn (Y : State) (H : ℝ) : 0 ≤ windowV Y H :=
  integral_nonneg (Y.family.balance_nn)

lemma window_balance (hy : occupied Y.family.x Y.family.b ⊆ closedBall 0 H) (d : ℝ) :
    (∫ z in closedBall 0 H, Y.family.balance d z) =
      windowV Y H - d * spanLength Y.family.x Y.family.b := by
  let A := occupied Y.family.x Y.family.b
  have hm : MeasurableSet A := occupied_measurable _ _
  have hi : Integrable (A.indicator (fun _ => d)) :=
    (integrableOn_const (occupied_bounded _ _).measure_lt_top.ne).integrable_indicator hm
  have he : Y.family.balance d = fun z =>
      Y.family.balance 0 z - A.indicator (fun _ => d) z := by
    funext z
    by_cases h : z ∈ A
    · rw [Y.family.balance_in d h, Y.family.balance_in 0 h, indicator_of_mem h]
      ring
    rw [Y.family.balance_out d h, Y.family.balance_out 0 h, indicator_of_notMem h, sub_zero]
  rw [he, integral_sub (Y.family.integrable_balance 0).integrableOn hi.integrableOn,
    setIntegral_indicator hm, inter_eq_right.mpr hy, setIntegral_const, smul_eq_mul, mul_comm _ d]
  rfl

lemma window_score (hy : occupied Y.family.x Y.family.b ⊆ closedBall 0 H) (a d : ℝ) :
    (∫ z in closedBall 0 H, Y.family.score a 1 d z) =
      windowE Y H + a * (windowV Y H - d * spanLength Y.family.x Y.family.b) := by
  have he := entropy_integrable phaseIdentity phaseMaximum Y.family.adm.injective
    Y.family.nn zero_le_one
  unfold Family.score
  rw [integral_add (he.div_const _).integrableOn
      ((Y.family.integrable_balance d).const_mul a).integrableOn,
    integral_div, integral_const_mul, window_balance hy]
  rfl

lemma lower_slope {A B C D : ℝ} (h : ∀ t : ℝ, 0 ≤ t → A + t*B ≤ C + t*D) : B ≤ D := by
  by_contra! hlt
  have h0 := h 0 le_rfl
  have hp : 0 < B-D := sub_pos.mpr hlt
  have ht := h ((C-A+1)/(B-D)) (div_nonneg (by linarith only [h0]) hp.le)
  linarith only [ht, div_mul_cancel₀ (C-A+1) hp.ne']

variable (pack : Packing X.family H d p)
    (hy : occupied Y.family.x Y.family.b ⊆ closedBall 0 H)

/-- Adjoin the copies without moving old sites or changing any old radius. -/
def enlarged : State := ⟨_, inferInstance, pack.insertAll Y.family hy⟩

lemma size_enlarged : size (enlarged pack hy) = size X + (Fintype.card T:ℝ)*size Y := by
  simp [enlarged, size]

lemma wt_enlarged :
    wt (enlarged pack hy) - wt X = factor p * wt Y := by
  simp only [wt, enlarged, pack.weight_insertAll Y.family hy, factor, Finset.sum_mul,
    add_sub_cancel_left]

lemma simultaneous (ha : 0 ≤ a) :
    energy X.family.x X.family.m 0 + factor p * windowE Y H +
      a * (X.V + factor p * (windowV Y H - d * spanLength Y.family.x Y.family.b)) ≤
    energy (enlarged pack hy).family.x (enlarged pack hy).family.m 0 +
      a * (enlarged pack hy).V := by
  have h := pack.integral_insertAll Y.family hy phaseIdentity phaseMaximum ha
  rw [← Finset.sum_mul, window_score hy] at h
  apply le_trans _ h
  rw [State.V, factor]
  exact le_of_eq (by ring)

theorem energy_gain :
    energy X.family.x X.family.m 0 + factor p * windowE Y H ≤
      energy (enlarged pack hy).family.x (enlarged pack hy).family.m 0 := by
  simpa only [zero_mul,add_zero] using simultaneous pack hy (a := 0) le_rfl

theorem exterior_lower :
    factor p * (windowV Y H - d * spanLength Y.family.x Y.family.b) ≤
      (enlarged pack hy).V - X.V := by
  exact le_sub_iff_add_le'.mpr (lower_slope (fun _ ha => simultaneous pack hy ha))

theorem deficit_gain (ha : 0 ≤ a) (μ : ℝ) :
    deficit a μ (enlarged pack hy) - deficit a μ X ≤
      factor p * (μ * wt Y - (∫ z in closedBall 0 H, Y.family.score a 1 1 z) +
        a * ((d-1) * spanLength Y.family.x Y.family.b)) := by
  have h := pack_gain (c := μ) Y.family pack hy ha
  rw [localGain, window_score hy] at h
  rw [deficit, deficit, window_score hy]
  unfold enlarged
  rw [factor, wt]
  linarith only [h]

end WeightedHilbert.Rate.Insert
