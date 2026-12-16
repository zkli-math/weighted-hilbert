import WeightedHilbert.RateScheduleInduction

/-!
# From quantitative rounds to near extremizers

Section 11.5. Starting with the one-point family, run the ascending
and descending schedules. The starting deficit and the exterior
term at the last scale are both absorbed into a fixed constant A.
No lower bound on the number of actual insertions is needed.
-/
noncomputable section
open Filter
namespace WeightedHilbert.Rate
open Insertion (State)
namespace Schedule

def start : State := ⟨Unit,inferInstance,Insertion.unitSite⟩

lemma start_size : size start = 1 := by simp [size,start]
lemma start_weight : wt start = 1 := by simp [wt,start,Insertion.unitSite,weight]
lemma start_exterior : start.V = 2 := exterior_unit

variable {a μ C A : ℝ} {j m : ℕ} {X Y : State}

lemma final_identity (a μ : ℝ) (X : State) :
    μ * wt X - energy X.family.x X.family.m 0 = deficit a μ X + a * X.V := by
  unfold deficit Insertion.F wt
  ring

/-- At the top scale both outcomes of the ascent give the same
estimate in terms of the weight. -/
lemma peak (hA : 0 ≤ A)
    (hb : (Finished m X ∧ deficit a μ X ≤ A * X.V) ∨
      deficit a μ X ≤ A / (R m)^4 * X.V) :
    deficit a μ X ≤ 2 * (A / (R m)^4) * wt X := by
  rcases hb with ⟨hd,he⟩|he
  · have hv := exterior_nn X
    have h₁ := mul_le_mul_of_nonneg_left hd hA
    have h₂ := mul_nonneg hA hv
    simp only [div_eq_mul_inv] at h₁ ⊢
    linarith only [he,h₁,h₂]
  · have h₁ := mul_le_mul_of_nonneg_left (exterior_upper X)
      (show 0 ≤ A / (R m)^4 by positivity)
    linarith only [he,h₁]

theorem Plan.finish (h : Plan a μ C A j m) (hj : j ≤ m)
    (hs : deficit a μ Schedule.start ≤ A / (R j)^4 * Schedule.start.V) :
    ∃ Y : State, 0 < wt Y ∧ size Y ≤ Real.exp (25600 * C^2 * R m) ∧
      μ * wt Y - energy Y.family.x Y.family.m 0 ≤ (4*A + a) / (R m)^4 * wt Y := by
  obtain ⟨X,hx,hsize,hpeak⟩ := h.ascend (X:=Schedule.start) (by rw [start_weight]; norm_num)
    hs hj le_rfl
  obtain ⟨Y,hw,hcard,hcost⟩ := h.descend hx hj le_rfl
  refine ⟨Y,hx.trans_le hw,?_,?_⟩
  · have hm : 0 < m := lt_of_lt_of_le (show 0 < j from lt_of_lt_of_le (by decide) h.start) hj
    have hc : budget C m m + budget C m m ≤ 25600 * C^2 * R m := by
      rw [budget_last C hm]
      exact le_of_eq (by ring)
    simpa only [start_size,mul_one] using card_comp hsize hcard hc
  · have hnn := h.A_nn
    have ht : 0 ≤ A / (R m)^4 := by positivity
    have h1 := peak hnn hpeak
    have h2 := mul_le_mul_of_nonneg_left (exterior_upper X) ht
    have h3 := mul_le_mul_of_nonneg_left hw ht
    rw [final_identity a μ Y]
    simp only [div_eq_mul_inv] at h1 h2 h3 hcost ⊢
    linarith only [h1,h2,h3,hcost]

end Schedule
open Schedule

/-- The quantitative construction before the final passage from
dyadic targets to an arbitrary prescribed number of points. -/
theorem examples_of_steps {a μ : ℝ} (ha : 0 ≤ a) (hs : Steps a μ) : Examples μ := by
  obtain ⟨C,hc,hstep⟩ := hs
  obtain ⟨j,hj⟩ := eventually_atTop.mp
    (hstep.and (eventually_ge_atTop (2:ℕ)))
  have hj' := (hj j le_rfl).2
  let A := max (2*C^2) (max a (deficit a μ start / 2) * (R j)^4)
  have hA : 2*C^2 ≤ A := le_max_left _ _
  have hA' : max a (deficit a μ start/2) ≤ A / (R j)^4 :=
    (le_div_iff₀ (pow_pos (R_pos j) 4)).mpr (le_max_right _ _)
  have hstart : deficit a μ start ≤ A / (R j)^4 * start.V := by
    rw [start_exterior]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp ((le_max_right _ _).trans hA')
  let K := max (25600*C^2) (4*A+a)
  have hK : 25600*C^2 ≤ K := le_max_left _ _
  have hK' : 4*A+a ≤ K := le_max_right _ _
  refine ⟨K,?_,?_⟩
  · exact (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 25600)
      (one_le_pow₀ hc)).trans hK
  filter_upwards [eventually_ge_atTop j] with m hm
  have hplan : Plan a μ C A j m :=
    ⟨ha,hc,hj',hA,(le_max_left _ _).trans hA',fun k hk => (hj k hk).1 m⟩
  obtain ⟨Y,hw,hn,hcost⟩ := hplan.finish hm hstart
  exact ⟨Y,hw,hn.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK (R_pos m).le)),
    hcost.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hK'
      (by positivity)) hw.le)⟩

end WeightedHilbert.Rate
