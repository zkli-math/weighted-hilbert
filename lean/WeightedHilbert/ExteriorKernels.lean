import WeightedHilbert.RegularEntranceCancel

/-!
# The two elementary integrals for the unvisited part of the density

Write r for the positive displacement divided by the distance to a site.
The functions left and right record the two terms f(-r) and f(r).
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace WeightedHilbert.Exterior

def left (r : ℝ) : ℝ := 1/(1+r)^2
def right (r : ℝ) : ℝ := if r < 1/2 then 1/(1-r)^2 else 0

def linear (r : ℝ) : ℝ := ((left r - 1) + (right r - 1)) / r^2
def square (r : ℝ) : ℝ := ((left r - 1)^2 + (right r - 1)^2) / r^2

theorem linear_integral :
    IntegrableOn linear (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), linear r) = 0 := by
  have he : linear = RegularEntrance.pair := by
    funext r
    unfold linear left right RegularEntrance.pair RegularEntrance.plus RegularEntrance.minus
    ring
  rw [he]
  exact RegularEntrance.pair_integral

private def root (r : ℝ) := (1+1/(1-r))^3/3

private def core (r : ℝ) := (2-r)^2/(1-r)^4

private lemma root_der {r : ℝ} (h : r < 1) :
    HasDerivAt root (core r) r := by
  have h' : 0 < 1-r := by linarith
  have hd := (((((hasDerivAt_const r (1 : ℝ)).div
    ((hasDerivAt_id' r).const_sub (1 : ℝ)) h'.ne').const_add 1).pow 3).div_const 3)
  convert hd using 1
  simp only [Pi.div_apply, show (3:ℕ)-1=2 from rfl, Nat.cast_ofNat]
  unfold core
  field_simp
  ring

private lemma core_id {r : ℝ} (hr : r ≠ 0) (h : r < 1) :
    (1 / (1-r)^2 - 1)^2 / r^2 = core r := by
  have hh : 0 < 1-r := by linarith
  unfold core
  field_simp
  ring

private lemma left_integral :
    IntegrableOn (fun r => (left r - 1)^2 / r^2) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), (left r - 1)^2 / r^2) = 7/3 := by
  have hd : ∀ r ∈ Ici (0 : ℝ),
      HasDerivAt (fun t => -root (-t)) (core (-r)) r := by
    intro r hr
    have h : -r < 1 := by linarith [mem_Ici.mp hr]
    simpa [Function.comp_def] using ((root_der h).comp r (hasDerivAt_id' r).neg).neg
  have he : EqOn (fun r => (left r - 1)^2 / r^2) (fun r => core (-r)) (Ioi 0) := by
    intro r hr
    have hp : 0 < r := hr
    simpa [left] using (core_id (neg_ne_zero.mpr hp.ne') (by linarith))
  have hn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ core (-r) := by
    intros
    unfold core
    positivity
  have ht : Tendsto (fun t => -root (-t)) atTop (𝓝 (-(1/3))) := by
    have hk : Tendsto (fun u : ℝ => 1/(1+u)) atTop (𝓝 0) := by
      simpa only [one_div] using
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id))
    simpa [root] using ((((hk.const_add 1).pow 3).div_const 3).neg)
  constructor
  · exact (integrableOn_Ioi_deriv_of_nonneg' hd hn ht).congr_fun he.symm measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi he,
      integral_Ioi_of_hasDerivAt_of_nonneg' hd hn ht]
    norm_num [root]

private lemma right_integral :
    IntegrableOn (fun r => (right r - 1)^2 / r^2) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), (right r - 1)^2 / r^2) = 25/3 := by
  let f := fun r => (right r - 1)^2 / r^2
  have he : EqOn f core (Ioo 0 (1/2)) := by
    intro r hr
    unfold f right
    rw [if_pos hr.2]
    exact core_id hr.1.ne' (by linarith [hr.2])
  have hc : ContinuousOn core (Icc 0 (1/2)) := by
    intro r hr
    have hh : 0 < 1-r := by linarith [hr.2]
    apply ContinuousAt.continuousWithinAt
    unfold core
    fun_prop (disch := positivity)
  have hh : (0 : ℝ) ≤ 1/2 := by norm_num
  have h₁ : (∫ r in Ioo (0 : ℝ) (1/2), f r) = 19/3 := by
    rw [setIntegral_congr_fun measurableSet_Ioo he, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hh, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := root) (fun r hr => root_der (by rw [uIcc_of_le hh] at hr; linarith [hr.2]))
        (hc.intervalIntegrable_of_Icc hh)]
    norm_num [root]
  have he' : EqOn f (fun r => 1/r^2) (Ioi (1/2)) := by
    intro r hr
    simp only [f, right, if_neg (not_lt.mpr (mem_Ioi.mp hr).le), zero_sub, neg_sq, one_pow]
  obtain ⟨h₂, h₃⟩ := RegularEntrance.pole_tail 0 (by norm_num : (0 : ℝ) < 1/2) 1
  have hi : IntegrableOn f (Ioi 0) := by
    rw [← Ioo_union_Ici_eq_Ioi (by norm_num : (0 : ℝ) < 1/2)]
    exact ((hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun he.symm
      measurableSet_Ioo).union ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
        (h₂.congr_fun he'.symm measurableSet_Ioi))
  refine ⟨hi, ?_⟩
  rw [RegularEntrance.split_tail hi (by norm_num : (0 : ℝ) < 1/2), h₁,
    setIntegral_congr_fun measurableSet_Ioi he', h₃]
  norm_num

/-- The exact L² error of the two multipliers. -/
theorem square_integral :
    IntegrableOn square (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), square r) = 32/3 := by
  unfold square
  simp only [add_div]
  refine ⟨left_integral.1.add right_integral.1, ?_⟩
  rw [integral_add left_integral.1 right_integral.1, left_integral.2, right_integral.2]
  norm_num

end WeightedHilbert.Exterior

