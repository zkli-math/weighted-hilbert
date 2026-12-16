import WeightedHilbert.RatePacketMass
import WeightedHilbert.RatePacketTails

/-!
# Packet weight, sign and cost

One choice of the parameters works for the two profiles. The small
interaction and the two unbounded ends each consume at most a quarter
of the gap in the diagonal term.
-/
noncomputable section
open Set MeasureTheory Metric Filter
namespace WeightedHilbert.Rate
open Insertion
namespace Packet
variable {I : Type} [Fintype I] [DecidableEq I]
variable {n k : ℕ} {a μ C ε δ B : ℝ} {t r : I → ℝ} {v : Fin n → ℂ}

structure Large (C δ : ℝ) (k : ℕ) : Prop where
  constant : 1 ≤ C
  gap : 0 < δ
  positive : 0 < k
  scale : 2408 * C ≤ R k
  tail : 602 * (1000 / R k ^ 4) ≤ δ / 4

lemma large_eventually (hc : 1 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ k in atTop, Large C δ k := by
  have ht : Tendsto R atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop (2408*C)),
    ht.eventually (eventually_ge_atTop (2408000/δ))] with k hk h₁ h₂
  refine ⟨hc,hδ,hk,h₁,?_⟩
  have h₃ : 2408000 / δ ≤ R k^4 := by
    apply le_trans h₂
    simpa only [pow_one] using pow_le_pow_right₀ (dyadic_ge_one k) (by decide : 1 ≤ 4)
  rw [div_le_iff₀ hδ] at h₃
  rw [← mul_div_assoc,div_le_iff₀ (pow_pos (R_pos k) _)]
  linarith

lemma Large.room (h : Large C δ k) : 2408 * C * R k ≤ width k := by
  apply le_trans (mul_le_mul_of_nonneg_right h.scale (R_pos k).le)
  rw [← sq]
  exact pow_le_pow_right₀ (dyadic_ge_one k) (by decide : 2 ≤ 9)

lemma Large.fits (h : Large C δ k) : 100 * R k ≤ width k :=
  (mul_le_mul_of_nonneg_right (by linarith [h.constant] : 100 ≤ 2408 * C)
    (R_pos k).le).trans h.room

def factorBound (C δ : ℝ) : ℝ := 1000000000*C + 1000 + 1204/δ

lemma factorBound_ge (hc : 1 ≤ C) (hδ : 0 < δ) :
    1000000000*C+1000 ≤ factorBound C δ ∧
      1204/δ ≤ factorBound C δ ∧ 602*C ≤ factorBound C δ ∧ 44 ≤ factorBound C δ := by
  unfold factorBound
  have : 0 < 1204/δ := by positivity
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

namespace Copies
variable (p : Copies k C ε a μ t r v)
include p

def family : Family (I × Fin n) where
  x := sites t r n
  b := radii r n
  m := mass (weightVec t r v)
  adm := admissible p.place p.profile.size p.positive
  nn i := zero_le_one.trans (p.unit_mass i)

def state : State := ⟨I × Fin n, inferInstance, p.family⟩

lemma weight_nn : 0 ≤ wt p.state := p.scales.trans p.weight_lo

lemma weight_lower (h : Large C δ k) : gain k * width k ≤ C * wt p.state :=
  p.place.lower.trans (mul_le_mul_of_nonneg_left p.weight_lo (zero_le_one.trans h.constant))

lemma weight_pos (h : Large C δ k) : 0 < wt p.state := by
  have hb := mul_pos (gain_pos h.positive) (width_pos k)
  exact pos_of_mul_pos_right (hb.trans_le (p.weight_lower h)) (zero_le_one.trans h.constant)

lemma weight_upper : wt p.state ≤ 602 * C * (gain k * width k) := by
  rw [mul_assoc]
  exact p.weight_hi.trans (mul_le_mul_of_nonneg_left p.place.upper (by norm_num))

lemma card : size p.state ≤ 43 * C * width k := by
  change (Fintype.card (I × Fin n):ℝ) ≤ _
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_comm _ (n:ℝ),mul_assoc]
  have hn : (n:ℝ) ≤ 43 := by exact_mod_cast p.profile.size
  exact mul_le_mul hn p.place.card (by positivity) (by norm_num)

lemma bounded (h : Large C δ k) : Bounded p.family (width k) := by
  refine ⟨width_ge_one k,support p.place p.profile.size p.positive h.fits,
    fun i => region_bound p.place p.profile.size h.fits (site_mem p.place i),
    p.unit_mass,?_⟩
  have hr := R_pos k
  have hd := width_pos k
  have hc := zero_lt_one.trans_le h.constant
  have hw : wt p.state ≤ 602*C*width k := by
    apply le_trans p.weight_upper
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hd.le (gain_le_one k))
      (by positivity)
  calc
    _ ≤ 4*(R k * wt p.state) := mul_le_mul_of_nonneg_left p.total_mass (by norm_num)
    _ ≤ 4*(R k*(602*C*width k)) := by gcongr
    _ = (2408*C*R k) * width k := by ring
    _ ≤ _ := by rw [sq];exact mul_le_mul_of_nonneg_right h.room hd.le

lemma balance (h : Large C δ k) :
    p.state.V - 1000/(R k)^4 * wt p.state ≤
      ∫ z in closedBall 0 (width k), p.family.balance 0 z :=
  le_trans (sub_le_sub_left (truncation_size p.weight_nn p.total_mass) _)
    (p.bounded h).balance_tail

lemma score (h : Large C δ k) (ha : a ≤ 1) :
    phase p.family.x 1 (weightVec t r v) +
      a * (p.state.V - spanLength p.family.x p.family.b) - 1000/(R k)^4 * wt p.state ≤
        ∫ z in closedBall 0 (width k), p.family.score a 1 1 z := by
  have he := phase_le_energy phaseIdentity phaseMaximum p.family.adm.injective
    (weightVec t r v) zero_le_one
  rw [one_pow] at he
  exact le_trans (sub_le_sub (add_le_add_right he _)
    (truncation_size p.weight_nn p.total_mass)) ((p.bounded h).score_tail ha)


lemma sign_error (he : 700000*ε ≤ δ/4) :
    |p.state.V - diag n v * (∑ i,r i)| ≤ δ/4 * ∑ i,r i :=
  p.exterior_error.trans (mul_le_mul_of_nonneg_right he p.scales)

lemma tail_error (h : Large C δ k) : 1000/(R k)^4 * wt p.state ≤ δ/4 * ∑ i,r i := by
  have hr := R_pos k
  calc
    _ ≤ 1000/(R k)^4 * (602 * ∑ i,r i) :=
      mul_le_mul_of_nonneg_left p.weight_hi (by positivity)
    _ = (602 * (1000/(R k)^4)) * ∑ i,r i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h.tail p.scales

lemma compare (h : Large C δ k) {x : ℝ} (hx : δ/2 * (∑ i,r i) ≤ x) :
    wt p.state ≤ factorBound C δ * x := by
  have hg := h.gap
  calc
    _ ≤ 602 * ∑ i,r i := p.weight_hi
    _ = 1204/δ * (δ/2 * ∑ i,r i) := by field_simp; ring
    _ ≤ _ := mul_le_mul (factorBound_ge h.constant hg).2.1 hx
      (mul_nonneg (by positivity) p.scales)
      ((by norm_num : (0:ℝ) ≤ 44).trans (factorBound_ge h.constant hg).2.2.2)

lemma rise (h : Large C δ k) (he : 700000*ε ≤ δ/4)
    (hs : (n:ℝ)+1+δ ≤ diag n v) :
    wt p.state ≤ factorBound C δ *
      ((∫ z in closedBall 0 (width k), p.family.balance 0 z) -
        spanLength p.family.x p.family.b) := by
  apply p.compare h
  have hl : spanLength p.family.x p.family.b = ((n:ℝ)+1) * (∑ i,r i) := p.length
  rw [hl]
  linarith only [(abs_le.mp (p.sign_error he)).1,p.tail_error h,p.balance h,
    mul_le_mul_of_nonneg_right hs p.scales]

lemma fall (h : Large C δ k) (he : 700000*ε ≤ δ/4)
    (hs : diag n v+δ ≤ (n:ℝ)+1) :
    wt p.state ≤ factorBound C δ * (spanLength p.family.x p.family.b - p.state.V) := by
  apply p.compare h
  have hl : spanLength p.family.x p.family.b = ((n:ℝ)+1) * (∑ i,r i) := p.length
  rw [hl]
  linarith only [(abs_le.mp (p.sign_error he)).2,
    mul_le_mul_of_nonneg_right hs p.scales,mul_nonneg h.gap.le p.scales]

end Copies
end Packet
end WeightedHilbert.Rate
