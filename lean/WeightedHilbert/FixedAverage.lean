import WeightedHilbert.Structure

/-!
# A constraint on the share at length 42

The minimizer of the weighted average is determined by a cancellation
of the two slopes. It stays in the certificate interval for shares in
a neighborhood of the limiting one. A strict supporting line gives
global minimality and uniqueness, even outside the interval.
-/
noncomputable section
open Filter Set Topology
namespace WeightedHilbert.Mixture

def average (p t : ℝ) := p * curve 42 t + (1-p) * curve 43 t

def tilt (p t : ℝ) := p * speed 42 t + (1-p) * speed 43 t

structure Balanced (p t : ℝ) : Prop where
  inside : p ∈ Ioo (0:ℝ) 1
  point : TestPoint t
  cancel : tilt p t = 0

variable {p s t a μ : ℝ}

theorem strict_tangent (hp : p ∈ Ioo (0:ℝ) 1) (ht : TestPoint t)
    (hs : 0 < s) (hne : s ≠ t) :
    average p t + (s-t) * tilt p t < average p s := by
  have h₁ := mul_lt_mul_of_pos_left (support_strict (Or.inl rfl) ht hs hne) hp.1
  have h₂ := mul_lt_mul_of_pos_left (support_strict (Or.inr rfl) ht hs hne) (sub_pos.mpr hp.2)
  unfold average tilt
  linarith only [h₁,h₂]

theorem Balanced.unique (h : Balanced p t) (hs : 0 < s) (hne : s ≠ t) :
    average p t < average p s := by
  simpa only [h.cancel,mul_zero,add_zero] using strict_tangent h.inside h.point hs hne

theorem Balanced.minimal (h : Balanced p t) :
    IsLeast (average p '' Ioi 0) (average p t) := by
  refine ⟨⟨t,h.point.pos,rfl⟩,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  rcases eq_or_ne s t with rfl | hn
  · exact le_rfl
  · exact (h.unique hs hn).le

theorem tilt_strict (hp : p ∈ Ioo (0:ℝ) 1) (hs : TestPoint s) (ht : TestPoint t)
    (hst : s < t) : tilt p s < tilt p t := by
  apply (mul_lt_mul_iff_right₀ (sub_pos.mpr hst)).mp
  linarith only [strict_tangent hp hs ht.pos hst.ne',strict_tangent hp ht hs.pos hst.ne]

theorem share_balances (ha : TestPoint a) : Balanced (share a) a := by
  obtain ⟨hl,hr⟩ := share_digits ha
  obtain ⟨h₁,h₂⟩ := signs ha
  have hne : speed 42 a - speed 43 a ≠ 0 := by linarith
  refine ⟨⟨by linarith,by linarith⟩,ha,?_⟩
  unfold tilt share
  field_simp
  ring

theorem balanced_near (h : Crossing a μ) : ∀ᶠ p in 𝓝 (share a), ∃ t, Balanced p t := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h.near
  let l := a-ε/2
  let r := a+ε/2
  have hl : l < a := by unfold l; linarith
  have hr : a < r := by unfold r; linarith
  have ht : ∀ t ∈ Icc l r, TestPoint t := by
    rintro t ⟨hl',hr'⟩
    apply he
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    unfold l at hl'
    unfold r at hr'
    constructor <;> linarith
  have hb := share_balances h.test
  have h₁ := tilt_strict hb.inside (ht l (left_mem_Icc.mpr (hl.trans hr).le)) h.test hl
  have h₂ := tilt_strict hb.inside h.test (ht r (right_mem_Icc.mpr (hl.trans hr).le)) hr
  rw [hb.cancel] at h₁ h₂
  have hc (y : ℝ) : ContinuousAt (fun p => tilt p y) (share a) := by unfold tilt; fun_prop
  filter_upwards [isOpen_Ioo.mem_nhds hb.inside,
    (hc l).eventually_lt continuousAt_const h₁,
    continuousAt_const.eventually_lt (hc r) h₂] with p hp hpl hpr
  have hcont : ContinuousOn (tilt p) (Icc l r) := by
    intro t hmem
    exact ((continuousAt_const.mul (speed_continuous (Or.inl rfl) (ht t hmem))).add
      (continuousAt_const.mul (speed_continuous (Or.inr rfl) (ht t hmem)))).continuousWithinAt
  obtain ⟨t,htr,heq⟩ := intermediate_value_Icc (hl.trans hr).le hcont ⟨hpl.le,hpr.le⟩
  exact ⟨t,hp,ht t htr,heq⟩

end WeightedHilbert.Mixture
