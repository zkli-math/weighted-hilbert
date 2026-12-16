import WeightedHilbert.InsertionIntegral
import WeightedHilbert.Scaling

/-!
# Insertion and the common parameter

This is the unit-background conclusion in the proof of Proposition 3.1.
A violation on one family supplies a strict uniform improvement on every
family, contradicting maximality of the exterior coefficient.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace WeightedHilbert
namespace Insertion

variable {a c : ℝ} {P : Allowances}

def unitSite : Family Unit :=
  ⟨fun _ => 0, fun _ => 1, fun _ => 1, ⟨by simp, by simp⟩, by simp⟩

def common (c : ℝ) : Allowances where
  permits X C := C = c * weight X.b X.m
  insert := by
    intro I J T _ _ _ X Y C D R d p pack hy h₁ h₂
    rw [h₁,h₂,pack.weight_insertAll Y hy,mul_add,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- The initial coefficient zero is admissible by phase maximization. -/
theorem valid_zero (hid : PhaseIdentity) (hmax : PhaseMaximum) (hc : WorksAux c) :
    Valid 0 (common c) := by
  intro I _ X C hC
  change C = c * weight X.b X.m at hC
  subst C
  obtain ⟨u, hu, hm⟩ := hmax X.x X.m X.nn 0
  have he := (hid X.x X.adm.injective u 0 le_rfl).2 hm
  simp only [phase, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero] at he
  rw [← hu, he, zero_mul, add_zero]
  exact (le_abs_self _).trans (hc X.x X.b X.adm u)

/-- Take the largest single coefficient valid on all finite families. -/
theorem maximal (h0 : Valid 0 P) (hs : ∃ C, P.permits unitSite C) :
    ∃ a : ℝ, 0 ≤ a ∧ Valid a P ∧ ∀ t : ℝ, Valid t P → t ≤ a := by
  let A := {t : ℝ | Valid t P}
  have hz : (0 : ℝ) ∈ A := h0
  have hb : BddAbove A := by
    obtain ⟨C,hC⟩ := hs
    refine ⟨(C - energy unitSite.x unitSite.m 0) / 2, ?_⟩
    intro t ht
    have h := (show Valid t P from ht) unitSite hC
    rw [show exterior unitSite.x unitSite.b unitSite.m = 2 from exterior_unit] at h
    linarith
  refine ⟨sSup A, le_csSup hb hz, ?_, fun t ht => le_csSup hb ht⟩
  intro I _ X C hC
  have he : IsClosed {t : ℝ | energy X.x X.m 0 + t * exterior X.x X.b X.m ≤ C} :=
    isClosed_le (by fun_prop) continuous_const
  exact (closure_minimal (s := A) (fun t ht => (show Valid t P from ht) X hC) he)
    (csSup_mem_closure ⟨0,hz⟩ hb)

/-- A strict violation persists under a slight increase in the charge on the
occupied region, followed by truncation to a fixed large interval. -/
theorem local_violation (hid : PhaseIdentity) (hmax : PhaseMaximum)
    {J : Type} [Fintype J] (Y : Family J) {D : ℝ}
    (h : a * spanLength Y.x Y.b <
      energy Y.x Y.m 1 + a * exterior Y.x Y.b Y.m - D) :
    ∃ d R : ℝ, 1 < d ∧ 0 < R ∧ occupied Y.x Y.b ⊆ closedBall 0 R ∧
      D < ∫ z in closedBall 0 R, Y.score a 1 d z := by
  let f (d : ℝ) := energy Y.x Y.m 1 +
    a * (exterior Y.x Y.b Y.m - d * spanLength Y.x Y.b)
  have he : D < f 1 := by
    unfold f
    linarith
  have hc : ContinuousAt f 1 := by unfold f; fun_prop
  have hev : ∀ᶠ d in 𝓝[>] (1 : ℝ), 1 < d ∧ D < f d :=
    (show ∀ᶠ d in 𝓝[>] (1 : ℝ), 1 < d from self_mem_nhdsWithin).and
      ((continuousAt_const.eventually_lt hc he).filter_mono nhdsWithin_le_nhds)
  obtain ⟨d, hd, hv⟩ := hev.exists
  obtain ⟨R₀, hsub⟩ := (isBounded_iff_subset_closedBall (0 : ℝ)).mp
    (occupied_bounded Y.x Y.b)
  have ht : Tendsto (fun R : ℝ => ∫ z in closedBall 0 R, Y.score a 1 d z)
      atTop (𝓝 (f d)) := by
    change Tendsto _ _ (𝓝 (energy Y.x Y.m 1 + a * (exterior Y.x Y.b Y.m -
      d * spanLength Y.x Y.b)))
    rw [← Y.integral_score hid hmax a d zero_le_one]
    exact (aecover_closedBall tendsto_id).integral_tendsto_of_countably_generated
      (Y.integrable_score hid hmax a d zero_le_one)
  obtain ⟨R, hR, hR₀, hgt⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and ((eventually_ge_atTop R₀).and
      (ht.eventually (lt_mem_nhds hv)))).exists
  exact ⟨d, R, hd, hR, hsub.trans (closedBall_subset_closedBall hR₀), hgt⟩

/-- Once R and d are fixed by the violating family, the same improvement k
works for every old configuration, even when its exterior integral is zero. -/
theorem improve (hid : PhaseIdentity) (hmax : PhaseMaximum) (ha : 0 ≤ a)
    (hvalid : Valid a P) {J : Type} [Fintype J] (Y : Family J) {D : ℝ} (hD : P.permits Y D)
    (h : a * spanLength Y.x Y.b <
      energy Y.x Y.m 1 + a * exterior Y.x Y.b Y.m - D) :
    ∃ k : ℝ, 0 < k ∧ Valid (a + k) P := by
  obtain ⟨d, R, hd, hR, hy, hg⟩ := local_violation hid hmax Y h
  let k := ((∫ z in closedBall 0 R, Y.score a 1 d z) - D) /
    (2 * R * d)
  have hd0 := zero_lt_one.trans hd
  have hdR : 0 < 2 * R * d := by positivity
  have hk : 0 < k := div_pos (sub_pos.mpr hg) hdR
  refine ⟨k, hk, ?_⟩
  intro I _ X C hC
  have hc : ∀ z ∈ (occupied X.x X.b)ᶜ, ContinuousAt (density X.x X.m) z := by
    intro z hz
    apply density_continuousAt
    intro i he
    exact hz (he.symm ▸ X.site_mem i)
  have hbound : k * exterior X.x X.b X.m ≤ C -
      (energy X.x X.m 0 + a * exterior X.x X.b X.m) := by
    apply exterior_of_packings X R d k _ hR hd (occupied_measurable _ _) hc
      (density_nonneg X.x X.nn) (density_integrableOn_exterior X.adm X.m)
    intro T _ p pack
    exact pack.bound_finite Y hy hid hmax ha hvalid hC hD hR hk.le (div_mul_cancel₀ _ hdR.ne')
  linarith

/-- The insertion principle for any rule of allowances additive under packing. -/
theorem transfer_allowances (hid : PhaseIdentity) (hmax : PhaseMaximum)
    (h0 : Valid 0 P) (hs : ∃ C, P.permits unitSite C) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ {I : Type} [Fintype I] (X : Family I) {C : ℝ}, P.permits X C →
      energy X.x X.m 1 + a * exterior X.x X.b X.m - C ≤ a * spanLength X.x X.b := by
  obtain ⟨a,ha,hv,htop⟩ := maximal h0 hs
  refine ⟨a,ha,?_⟩
  intro I _ X C hC
  by_contra! h
  obtain ⟨k,hk,hnew⟩ := improve hid hmax ha hv X hC h
  exact (lt_add_of_pos_right a hk).not_ge (htop _ hnew)

end Insertion

/-- Proposition 3.1, through the unit-background estimate.
The coefficient is uniform over all finite index types and auxiliary radii. -/
theorem insertion_unit (hid : PhaseIdentity) (hmax : PhaseMaximum)
    {c : ℝ} (hc : WorksAux c) : ∃ a : ℝ, 0 ≤ a ∧ UnitEstimate a c := by
  obtain ⟨a,ha,hu⟩ := Insertion.transfer_allowances hid hmax
    (Insertion.valid_zero hid hmax hc) ⟨_,rfl⟩
  exact ⟨a,ha,fun {_} _ x b m hb hm => hu ⟨x,b,m,hb,hm⟩ rfl⟩

end WeightedHilbert
