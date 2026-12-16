import WeightedHilbert.CurveSlope

/-!
# A quadratic remainder in the two supporting lines

The reciprocal term alone supplies a positive lower bound for the
curvature. The constants 7 and 1 here come from the upper bounds on
the individual model masses and on the parameter on our interval.
-/
noncomputable section
open Filter Topology
namespace WeightedHilbert.Mixture
open Regular

variable {n : ℕ} {s t a μ : ℝ}

lemma below_one (ht : TestPoint t) : t ≤ 1 := by
  have h := (abs_lt.mp ht.location).2
  norm_num [Pencil.c] at h
  linarith

lemma total_le (hn : n = 42 ∨ n = 43) (ha : TestPoint a) :
    total n a ≤ 7*((n:ℝ)+1) := by
  have hm := Q_masses (by omega : 33 ≤ n) (by omega) ha (solves' hn ha)
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (Approx.range (by omega : 33 ≤ n) (by omega) i (hm i)).2.le
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  unfold total
  linarith only [he]

theorem support_square (hn : n = 42 ∨ n = 43) (ha : TestPoint a) (ht : TestPoint t) :
    curve n a + (t-a)*speed n a + (t-a)^2/7 ≤ curve n t := by
  have hs := modelBound_curve (by omega : 0 < n) t (vector n a)
  rw [model,sum_vector hn ha,Complex.normSq_mul,Complex.normSq_ofReal] at hs
  have hn' : Complex.normSq ((n : ℂ)+1) = ((n : ℝ)+1)^2 := by
    rw [Complex.normSq_apply]
    simp
    ring
  rw [hn'] at hs
  have hp := ht.pos
  have hd : a*a*((n:ℝ)+1)^2 / (t*((n:ℝ)+1)) =
      (2*a-t)*((n:ℝ)+1) + (t-a)^2*((n:ℝ)+1)/t := by field_simp; ring
  have h₁ := mul_le_mul_of_nonneg_left (total_le hn ha) (sq_nonneg (t-a))
  have h₂ := le_div_self (by positivity : 0 ≤ (t-a)^2*((n:ℝ)+1)) ht.pos (below_one ht)
  rw [hd] at hs
  apply (mul_le_mul_iff_left₀ (total_pos hn ha)).mp
  rw [add_mul,add_mul,speed,mul_assoc,div_mul_cancel₀ _ (total_pos hn ha).ne',value_at hn ha]
  unfold total at *
  linarith only [hs,h₁,h₂]

def slopeGap (t : ℝ) := speed 42 t - speed 43 t

def bend (a : ℝ) := deriv (tilt (share a)) a

def coefficient (a : ℝ) := slopeGap a ^ 2 / (2*bend a)

lemma slopeGap_pos (ha : TestPoint a) : 0 < slopeGap a := by
  obtain ⟨hl,hr⟩ := signs ha
  unfold slopeGap
  linarith

lemma tilt_derivative (ha : TestPoint a) :
    HasDerivAt (tilt (share a)) (bend a) a := by
  have h : DifferentiableAt ℝ (tilt (share a)) a :=
    ((differentiableAt_const _).mul (speed_differentiable (Or.inl rfl) ha)).add
      ((differentiableAt_const _).mul (speed_differentiable (Or.inr rfl) ha))
  exact h.hasDerivAt

lemma average_derivative (p : ℝ) (ht : TestPoint t) :
    HasDerivAt (average p) (tilt p t) t :=
  ((derivative_at (Or.inl rfl) ht).const_mul p).add
    ((derivative_at (Or.inr rfl) ht).const_mul (1-p))

lemma average_eq (h : Crossing a μ) (p : ℝ) : average p a = μ := by
  rw [average,h.left,h.right]
  ring

lemma average_lower (h : Crossing a μ) (ht : TestPoint t) :
    μ + (t-a)^2/7 ≤ average (share a) t := by
  obtain ⟨⟨hp,hq⟩,_,he⟩ := share_balances h.test
  have hl := mul_le_mul_of_nonneg_left (support_square (Or.inl rfl) h.test ht) hp.le
  have hr := mul_le_mul_of_nonneg_left (support_square (Or.inr rfl) h.test ht) (sub_nonneg.mpr hq.le)
  rw [h.left] at hl
  rw [h.right] at hr
  unfold average
  unfold tilt at he
  linarith only [hl,hr,congrArg (fun q => (t-a)*q) he]

end WeightedHilbert.Mixture
