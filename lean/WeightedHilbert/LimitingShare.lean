import Mathlib.Analysis.Calculus.LocalExtr.Basic
import WeightedHilbert.SlopeBoxes
import WeightedHilbert.Valley

/-!
# The limiting proportion of weighted mass

The costs are valid in a common neighborhood independent of the
list. At any accumulation point of the first fraction the weighted
average of the two curves has a local minimum at the crossing.
Its derivative determines the fraction.
-/
noncomputable section
open Filter Topology Set
namespace WeightedHilbert.Mixture

variable {a μ t : ℝ} {n m : ℕ} {x b : Fin n → ℝ} {f : Tab.Data.Files}

/-- Normalized value and three fractions of weighted mass. -/
structure Estimates (z p q r : ℝ) : Prop where
  first : 0 ≤ p
  second : 0 ≤ q
  rest : 0 ≤ r
  sum : p + q + r = 1
  cost : ∀ t : ℝ, TestPoint t → z ≤ curve 42 t * p + curve 43 t * q + tabLevel * r

theorem estimates_of_checks (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (hn : 1 ≤ n) (hx : StrictMono x) (hb : Nearest x b) (u : Fin n → ℂ) (hu : u ≠ 0) :
    Estimates (|H x u| / W b u) (blockWeight 42 b u / W b u) (blockWeight 43 b u / W b u)
      (outside b u / W b u) := by
  classical
  have hp := W_pos hb.toAdmissible hu
  have h₁ (k) : 0 ≤ blockWeight k b u := by
    apply Finset.sum_nonneg
    intro i _
    split_ifs
    · exact div_nonneg (mass_nonneg _ _) (hb.pos _).le
    · exact le_rfl
  have h₂ : 0 ≤ outside b u := by
    apply Finset.sum_nonneg
    intro i _
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mass_nonneg _ _) (hb.pos _).le
  refine ⟨div_nonneg (h₁ _) hp.le,div_nonneg (h₁ _) hp.le,div_nonneg h₂ hp.le,?_,?_⟩
  · rw [← add_div,← add_div,← split_weight hb.pos,div_self hp.ne']
  · intro t h
    rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div,← add_div]
    exact div_le_div_of_nonneg_right (nearby_of_checks hr ht h hn hx hb u) hp.le

theorem identify (h : Crossing a μ) {p : ℝ}
    (hh : ∀ t, TestPoint t → μ ≤ curve 42 t * p + curve 43 t * (1-p)) :
    p = share a := by
  let F (t : ℝ) := curve 42 t * p + curve 43 t * (1-p)
  have hF : IsLocalMin F a := by
    change ∀ᶠ t in 𝓝 a, F a ≤ F t
    filter_upwards [h.near] with t ht
    have he : F a = μ := by unfold F; rw [h.left,h.right]; ring
    rw [he]
    exact hh t ht
  have hd : HasDerivAt F (speed 42 a * p + speed 43 a * (1-p)) a :=
    ((derivative (Or.inl rfl) h).mul_const p).add
      ((derivative (Or.inr rfl) h).mul_const (1-p))
  have he := hF.hasDerivAt_eq_zero hd
  obtain ⟨h₁,h₂⟩ := signs h.test
  rw [share,eq_div_iff (sub_pos.mpr (h₂.trans h₁)).ne']
  linarith only [he]

variable {ι : Type*} {l : Filter ι} {Z P Q R : ι → ℝ}

theorem limiting_share (h : Crossing a μ)
    (he : ∀ k, Estimates (Z k) (P k) (Q k) (R k)) (hz : Tendsto Z l (𝓝 μ)) :
    Tendsto P l (𝓝 (share a)) ∧ Tendsto Q l (𝓝 (1-share a)) ∧ Tendsto R l (𝓝 0) := by
  have hc : Tendsto R l (𝓝 0) := by
    have hg : Tendsto (fun k => (μ-Z k)/(μ-tabLevel)) l (𝓝 0) := by
      simpa using (hz.const_sub μ).div_const (μ-tabLevel)
    refine squeeze_zero (fun k => (he k).rest) (fun k => ?_) hg
    have hh := (he k).cost a h.test
    rw [h.left,h.right] at hh
    rw [le_div_iff₀ (sub_pos.mpr h.tab_lt)]
    linarith only [hh,congrArg (μ * ·) (he k).sum]
  have hp : Tendsto P l (𝓝 (share a)) := by
    have hb : ∀ᶠ k in l, P k ∈ Icc (0:ℝ) 1 := by
      apply Eventually.of_forall
      intro k
      exact ⟨(he k).first,by linarith only [(he k).second,(he k).rest,(he k).sum]⟩
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hb ?_
    intro p _ hcl
    apply identify h
    intro t ht
    let F (y : ℝ) := curve 42 t * y + curve 43 t * (1-y)
    have hf : ∀ k, Z k ≤ F (P k) := by
      intro k
      have hsmall := (small_level.trans (ht.digits 43 (Or.inr rfl)).1).le
      unfold F
      linarith only [(he k).cost t ht,congrArg (curve 43 t * ·) (he k).sum,
        mul_le_mul_of_nonneg_right hsmall (he k).rest]
    change μ ≤ F p
    by_contra! hbad
    obtain ⟨d,hd,hd'⟩ := exists_between hbad
    have hcf : ContinuousAt F p := by unfold F; fun_prop
    have hfreq : ∃ᶠ k in l, F (P k) < d :=
      (hcl.continuousAt_comp hcf).frequently (gt_mem_nhds hd)
    obtain ⟨k,hk,hk'⟩ := (hfreq.and_eventually (hz.eventually (lt_mem_nhds hd'))).exists
    exact hk.not_ge (hk'.trans_le (hf k)).le
  have hq : Tendsto Q l (𝓝 (1-share a)) := by
    have h₁ := (hp.const_sub 1).sub hc
    rw [sub_zero] at h₁
    exact h₁.congr' (Eventually.of_forall fun k => by
      linarith only [(he k).sum])
  exact ⟨hp,hq,hc⟩

end WeightedHilbert.Mixture
