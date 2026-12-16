import Mathlib.Analysis.Calculus.Deriv.MeanValue
import WeightedHilbert.RegularChangesContinuity
import WeightedHilbert.RegularChangesCost

/-!
# Integrating the regular differential estimates

The tests are needed only away from finitely many points on each
internal gap. The actual price is continuous on the closed interval.
-/
noncomputable section
open MeasureTheory Set Filter
namespace WeightedHilbert.RegularChanges
open Stopping Strings Regular

variable {n : ℕ} {m : Fin n → ℝ} {D : ℝ} {i j : Fin n}

/-- The numerical hypotheses (8.8) and (8.9) for the gap from i to j.
Index j.rev is the reverse ray of the next site. -/
structure Smooth (m : Fin n → ℝ) (D : ℝ) (i j : Fin n) : Prop where
  price : 11/2 < P m D i 1
  saving : 3/4 < ∫ v in Ioi (0 : ℝ), R m i v / (max 1 v)^2
  pieces : ∃ bad : Finset ℝ, ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ bad →
    ∃ g, HasDerivAt (P m D i) g y ∧ (1-y)*g - P m D i y ≤ 3/4 ∧
      1/1000000 - (∫ v in Ioo (0 : ℝ) (1/(2*y)), R m j.rev v/(1-η*y*v)^2) ≤ g

/-- A finite exceptional set does not affect the derivative lower bound
for differences of a continuous function. -/
lemma finite_pieces {f : ℝ → ℝ} {c a b : ℝ} (bad : Finset ℝ) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ bad → ∃ g, HasDerivAt f g x ∧ c ≤ g) :
    c * (b-a) ≤ f b - f a := by
  classical
  induction bad using Finset.induction_on generalizing a b with
  | empty =>
    rcases hab.eq_or_lt with rfl|hab
    · simp
    have hf' : DifferentiableOn ℝ f (Ioo a b) := by
      intro x hx
      obtain ⟨_, h, _⟩ := hd x hx (by simp)
      exact h.differentiableAt.differentiableWithinAt
    obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope f hab hf hf'
    obtain ⟨g, hg, hcg⟩ := hd x hx (by simp)
    rw [hg.deriv] at he
    exact (le_div_iff₀ (sub_pos.mpr hab)).mp (hcg.trans_eq he)
  | @insert x s _ ih =>
    by_cases h : x ∈ Ioo a b
    · have hl := ih h.1.le (hf.mono (Icc_subset_Icc_right h.2.le)) (by
        intro y hy hn
        exact hd y ⟨hy.1, hy.2.trans h.2⟩ (by simp [hy.2.ne, hn]))
      have hr := ih h.2.le (hf.mono (Icc_subset_Icc_left h.1.le)) (by
        intro y hy hn
        exact hd y ⟨h.1.trans hy.1, hy.2⟩ (by simp [hy.1.ne', hn]))
      linarith
    · apply ih hab hf
      intro y hy hn
      have hne : y ≠ x := fun he => h (he ▸ hy)
      exact hd y hy (by simp [hne, hn])

lemma smooth_slope (hc : ContinuousOn (P m D i) (Icc 0 1))
    (hij : i.val + 1 = j.val) (hs : Smooth m D i j) :
    Slope (ray m D i) := by
  intro v z hv hvz hz
  obtain ⟨s, hs⟩ := hs.pieces
  have hne : i.val + 1 ≠ n := by omega
  have hc' : ContinuousOn (fun y => (y-1)*P m D i y) (Icc v z) :=
    (continuousOn_id.sub continuousOn_const).mul (hc.mono (Icc_subset_Icc hv hz))
  have h := finite_pieces (c := -(3/4)) s hvz hc' (by
    intro y hy hn
    obtain ⟨g, hg, he, _⟩ := hs y ⟨hv.trans_lt hy.1, hy.2.trans_le hz⟩ hn
    refine ⟨_, ((hasDerivAt_id' y).sub_const (1 : ℝ)).mul hg, ?_⟩
    linarith)
  simp only [ray, allowance, if_neg hne]
  linarith

/-- Enlarge the moving domain and its nonnegative kernel simultaneously. -/
lemma compare_backward {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0))
    (hf : ∀ v, 0 < v → 0 ≤ f v) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (he : η*y ≤ x) :
    (∫ v in Ioo (0 : ℝ) (1/(2*y)), f v/(1-η*y*v)^2) ≤ backward f x := by
  have hy := hx.trans_le hxy
  have hη : 0 < η := by norm_num [η]
  have hd : Ioo 0 (1/(2*y)) ⊆ Ioo 0 (1/(2*x)) :=
    Ioo_subset_Ioo le_rfl (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hd' : Ioo 0 (1/(2*y)) ⊆ Ioo 0 (1/(2*(η*y))) :=
    Ioo_subset_Ioo le_rfl (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hi' := backward_int hi hx
  refine le_trans (setIntegral_mono_on ((backward_int hi (mul_pos hη hy)).mono_set hd')
    (hi'.mono_set hd) measurableSet_Ioo ?_) ?_
  · intro v hv
    have hvx := (lt_div_iff₀ (by positivity : 0 < 2*x)).mp (hd hv).2
    have hl : 0 < 1-x*v := by linarith
    have hr : 1-x*v ≤ 1-η*y*v :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right he hv.1.le) 1
    exact div_le_div_of_nonneg_left (hf v hv.1) (by positivity) (pow_le_pow_left₀ hl.le hr 2)
  · refine setIntegral_mono_set hi' ?_ (Eventually.of_forall fun _ h => hd h)
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun v hv =>
      div_nonneg (hf v hv.1) (sq_nonneg _)

/-- The integrated estimate on [q u,u] with the single backward integral
taken at the left endpoint. -/
lemma smooth_lower (hc : ContinuousOn (P m D i) (Icc 0 1))
    (hi : IntegrableOn (R m j.rev) (Ioi 0)) (hm : ∀ i, 0 < m i)
    (hs : Smooth m D i j) {q u : ℝ} (hq : q ∈ Icc η 1) (hu : u ∈ Ioc (0 : ℝ) 1) :
    (1/1000000 - backward (R m j.rev) (q*u)) * (u-q*u) ≤
      P m D i u - P m D i (q*u) := by
  have hqu := mul_pos (ratio hq).1 hu.1
  have hle := mul_le_of_le_one_left hu.1.le hq.2
  obtain ⟨s, hs⟩ := hs.pieces
  apply finite_pieces s hle (hc.mono (Icc_subset_Icc hqu.le hu.2))
  intro y hy hn
  obtain ⟨g, hg, _, he⟩ := hs y ⟨hqu.trans hy.1, hy.2.trans_le hu.2⟩ hn
  have hc' := compare_backward hi (R_nonneg hm _) hqu hy.1.le
    (mul_le_mul hq.1 hy.2.le (hqu.trans hy.1).le (ratio hq).1.le)
  exact ⟨g, hg, (sub_le_sub_left hc' _).trans he⟩

end WeightedHilbert.RegularChanges
