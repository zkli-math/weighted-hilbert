import WeightedHilbert.RatePacketProfiles
import WeightedHilbert.RatePacketBounds
import WeightedHilbert.RateProduct

/-!
# The two packets in Section 11.4

The scale sum gives the density, the profile slopes determine the
two signs, and the product identity pays for the fourth-order error.
-/
noncomputable section
open Set MeasureTheory Metric Filter
namespace WeightedHilbert.Rate
open Insertion
variable {a μ C ε δ : ℝ}

namespace Packet
namespace Copies
variable {I : Type} [Fintype I] [DecidableEq I] {n k : ℕ} {t r : I → ℝ} {v : Fin n → ℂ}
variable (p : Copies k C ε a μ t r v)
include p

/-- The product discrepancy and the loss on the two rays are both of order R⁻⁴ W. -/
lemma cost (h : Large C δ k) (ha : a ≤ 1) :
    μ * wt p.state - factorBound C δ / (R k)^4 * wt p.state ≤
      ∫ z in closedBall 0 (width k), p.family.score a 1 1 z := by
  have hprod := product_error p.place p.profile (span p.place p.profile.size p.positive)
    (exterior_formula p.place p.profile.size p.positive _)
  have h₁ : μ * wt p.state + a * spanLength p.family.x p.family.b - a * p.state.V -
      phase p.family.x 1 (weightVec t r v) ≤ 1000000000 * C / (R k)^4 * wt p.state :=
    (abs_le.mp hprod).2
  have h₂ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (factorBound_ge h.constant h.gap).1 (show 0 ≤ (R k)^4 by positivity)) p.weight_nn
  rw [add_div] at h₂
  exact le_trans (by linarith only [h₁,h₂]) (p.score h ha)

theorem packet (h : Large C δ k) (ha : a ≤ 1) (he : 700000*ε ≤ δ/4) (up : Bool)
    (hu : up = true → (n:ℝ)+1+δ ≤ diag n v)
    (hd : up = false → diag n v+δ ≤ (n:ℝ)+1) :
    Packet a μ (factorBound C δ) k up p.state := by
  obtain ⟨_,_,hb,hl⟩ := factorBound_ge h.constant h.gap
  have hc := h.constant
  have hw := width_pos k
  exact {
    inside := (p.bounded h).inside
    card := p.card.trans (mul_le_mul_of_nonneg_right (by linarith) hw.le)
    pos := p.weight_pos h
    lower := (p.weight_lower h).trans (mul_le_mul_of_nonneg_right (by linarith) p.weight_nn)
    upper := p.weight_upper.trans
      (mul_le_mul_of_nonneg_right hb (mul_pos (gain_pos h.positive) hw).le)
    length := p.length_le.trans (mul_le_mul_of_nonneg_right hl p.weight_nn)
    rise := fun hi => p.rise h he (hu hi)
    fall := fun hi => p.fall h he (hd hi)
    cost := p.cost h ha
  }

end Copies

/-- The same gap can be used for the two signs. -/
lemma uniform_gap (hv : PacketProfiles a μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ up : Bool, ∃ (n : ℕ) (v : Fin n → ℂ),
      0 < n ∧ ProductData a μ v ∧ (∀ j, 3 ≤ mass v j) ∧
      (up = true → (n:ℝ)+1+δ ≤ diag n v) ∧
      (up = false → diag n v+δ ≤ (n:ℝ)+1) := by
  obtain ⟨n,v,hn,hv',hm,hu,_⟩ := hv true
  obtain ⟨l,w,hl,hw,hm',_,hd⟩ := hv false
  let δ := min (diag n v - ((n:ℝ)+1)) (((l:ℝ)+1)-diag l w)
  have hδ : 0 < δ := lt_min (sub_pos.mpr (hu rfl)) (sub_pos.mpr (hd rfl))
  refine ⟨δ,hδ,?_⟩
  intro up
  cases up with
  | true =>
    refine ⟨n,v,hn,hv',hm,fun _ => ?_,by simp⟩
    have : δ ≤ diag n v - ((n:ℝ)+1) := min_le_left _ _
    linarith
  | false =>
    refine ⟨l,w,hl,hw,hm',by simp,fun _ => ?_⟩
    have : δ ≤ ((l:ℝ)+1)-diag l w := min_le_right _ _
    linarith

end Packet

/-- The density, signed exterior and cost estimates for both packet types. -/
theorem packets (_ha : 0 < a) (ha' : a ≤ 1) (hv : PacketProfiles a μ) (hp : Placement) :
    Packets a μ := by
  obtain ⟨δ,hδ,hv'⟩ := Packet.uniform_gap hv
  let ε := min (1/2000:ℝ) (δ/2800000)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hs : ε ≤ 1/2000 := min_le_left _ _
  have he : 700000*ε ≤ δ/4 := by
    have : ε ≤ δ / 2800000 := min_le_right _ _
    linarith
  obtain ⟨C,hc,hp⟩ := hp
  refine ⟨Packet.factorBound C δ,le_trans (by norm_num : (1:ℝ) ≤ 44)
    (Packet.factorBound_ge hc hδ).2.2.2,?_⟩
  filter_upwards [hp ε hε,Packet.large_eventually hc hδ] with k h₁ h₂
  obtain ⟨I,fin,dec,t,r,htr⟩ := h₁
  intro up
  obtain ⟨n,v,hn,hv,hm,hu,hd⟩ := hv' up
  have p : Packet.Copies k C ε a μ t r v := ⟨htr,hv,hn,hm,hε.le,hs⟩
  exact ⟨p.state,p.packet h₂ ha' he up hu hd⟩

end WeightedHilbert.Rate
