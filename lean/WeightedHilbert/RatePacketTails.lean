import WeightedHilbert.RateBase
import WeightedHilbert.Phase
import WeightedHilbert.WarmupTails

/-!
# Truncating the packet integrals

Each pole is controlled on the two rays by multiples of z⁻².
The same positive majorant, with one logarithm, controls the two
integrands required for the packet signs and for the energy.
-/
noncomputable section
open Set MeasureTheory Metric Real
namespace WeightedHilbert.Rate
open Insertion
namespace Packet
variable {J : Type} [Fintype J]

structure Bounded (Y : Family J) (D : ℝ) : Prop where
  width : 1 ≤ D
  inside : occupied Y.x Y.b ⊆ closedBall 0 D
  center : ∀ i, |Y.x i| ≤ D/2
  unit : ∀ i, 1 ≤ Y.m i
  total : 4 * (∑ i, Y.m i) ≤ D ^ 2

namespace Bounded
variable {Y : Family J} {D z a : ℝ} (h : Bounded Y D)
include h

lemma poles (hz : D < |z|) (i : J) :
    1 / (2*|z|)^2 ≤ pole Y.x Y.m i z ∧
      pole Y.x Y.m i z ≤ 4 * Y.m i / z^2 := by
  have hp := zero_lt_one.trans_le (h.width.trans hz.le)
  have h₁ : |z|/2 ≤ |z - Y.x i| := by
    have he := abs_sub_le z (Y.x i) 0
    simp only [sub_zero] at he
    linarith [h.center i]
  have h₂ : |z - Y.x i| ≤ 2*|z| := by linarith [h.center i,abs_sub z (Y.x i)]
  have h₃ : |z|^2/4 ≤ (z - Y.x i)^2 := by
    have ht := pow_le_pow_left₀ (half_pos hp).le h₁ 2
    rw [sq_abs] at ht
    linarith
  have h₄ : (z - Y.x i)^2 ≤ (2*|z|)^2 :=
    (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h₂ 2)
  have h₅ : 0 < (z - Y.x i)^2 := lt_of_lt_of_le (by positivity) h₃
  unfold pole
  refine ⟨div_le_div₀ (Y.nn i) (h.unit i) h₅ h₄,?_⟩
  calc
    _ ≤ Y.m i / (|z|^2/4) := div_le_div_of_nonneg_left (Y.nn i) (by positivity) h₃
    _ = _ := by rw [sq_abs]; ring

lemma bound_density (hz : D < |z|) :
    density Y.x Y.m z ≤ 4*(∑ i,Y.m i)/z^2 ∧ 4*(∑ i,Y.m i)/z^2 ≤ 1 := by
  have hp := zero_lt_one.trans_le (h.width.trans hz.le)
  constructor
  · rw [Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => (h.poles hz i).2
  · have he := pow_le_pow_left₀ (zero_le_one.trans h.width) hz.le 2
    rw [sq_abs] at he
    rw [div_le_iff₀ (by have := abs_pos.mp hp; positivity), one_mul]
    exact h.total.trans he

lemma log_pole (hz : D < |z|) (i : J) :
    -Real.log (pole Y.x Y.m i z) ≤ 2+2*Real.log |z| := by
  have hp := zero_lt_one.trans_le (h.width.trans hz.le)
  have he := log_le_log (by positivity) (h.poles hz i).1
  rw [one_div,log_inv,log_pow,log_mul (by norm_num) hp.ne'] at he
  norm_num only [Nat.cast_ofNat] at he
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

lemma entropy_bound (hz : D < |z|) :
    entropy Y.x Y.m 1 z ≤ (4+2*log |z|) * density Y.x Y.m z := by
  have hd := density_nonneg Y.x Y.nn z
  have he := (h.bound_density hz).1.trans (h.bound_density hz).2
  have hphi : phi (1 + density Y.x Y.m z) ≤ 2 * density Y.x Y.m z := by
    unfold phi
    exact mul_le_mul (by linarith)
      (by linarith [log_le_sub_one_of_pos (show 0 < 1+density Y.x Y.m z by positivity)])
      (log_nonneg (by linarith)) (by norm_num)
  have hsum : -(∑ i, phi (pole Y.x Y.m i z)) ≤ (2+2*log |z|)*density Y.x Y.m z := by
    rw [← Finset.sum_neg_distrib,density,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold phi
    rw [mul_comm,← neg_mul]
    exact mul_le_mul_of_nonneg_right (h.log_pole hz i) (div_nonneg (Y.nn i) (sq_nonneg _))
  rw [entropy,show phi 1 = 0 by simp [phi]]
  linarith

lemma majorize (ha : a ≤ 1) (hz : D < |z|) :
    Y.balance 0 z ≤ 20 * (∑ i,Y.m i) * ((1+2*log |z|)/z^2) ∧
    Y.score a 1 1 z ≤ 20 * (∑ i,Y.m i) * ((1+2*log |z|)/z^2) := by
  have ho : z ∉ occupied Y.x Y.b := by
    intro hm
    have hb := h.inside hm
    rw [mem_closedBall,Real.dist_eq,sub_zero] at hb
    exact hz.not_ge hb
  have hd := density_nonneg Y.x Y.nn z
  have hl := log_nonneg (h.width.trans hz.le)
  have he : entropy Y.x Y.m 1 z / (2*π) ≤ (4+2*log |z|) * density Y.x Y.m z := by
    apply le_trans (div_le_div_of_nonneg_right (h.entropy_bound hz) (by positivity))
    exact div_le_self (by positivity) (by linarith [Real.two_le_pi])
  have hm : (5+2*log |z|) * density Y.x Y.m z ≤
       20 * (∑ i,Y.m i) * ((1+2*log |z|)/z^2) := by
    calc
      _ ≤ (5+10*log |z|) * (4*(∑ i,Y.m i)/z^2) :=
        mul_le_mul (by linarith) (h.bound_density hz).1 hd (by positivity)
      _ = _ := by ring
  rw [Family.score,Y.balance_out _ ho,Y.balance_out _ ho]
  exact ⟨by linarith [mul_nonneg hl hd],by linarith [mul_le_mul_of_nonneg_right ha hd]⟩

end Bounded

/-- Integrate the same bound on the two rays using reflection. -/
lemma truncate {f : ℝ → ℝ} {D P : ℝ} (hD : 1 ≤ D)
    (hf : Integrable f) (hb : ∀ z, D < |z| → f z ≤ 20*P*((1+2*log |z|)/z^2)) :
    (∫ z, f z) - 40*P*((3+2*log D)/D) ≤ ∫ z in closedBall 0 D, f z := by
  have rays : (closedBall (0:ℝ) D)ᶜ = Iio (-D) ∪ Ioi D := by
    ext z
    rw [mem_compl_iff,mem_closedBall,Real.dist_eq,sub_zero,not_le,lt_abs,
      mem_union,mem_Iio,mem_Ioi]
    constructor <;> intro h <;> rcases h with h|h <;> first | left;linarith | right;linarith
  have hd : Disjoint (Iio (-D)) (Ioi D) := by
    exact Set.disjoint_left.mpr fun z hz hz' => by linarith [mem_Iio.mp hz,mem_Ioi.mp hz']
  have hh := integral_add_compl (measurableSet_closedBall (x := (0:ℝ)) (ε := D)) hf
  rw [rays,setIntegral_union hd measurableSet_Ioi hf.integrableOn hf.integrableOn,
    ← integral_Iic_eq_integral_Iio,← integral_comp_neg_Ioi] at hh
  obtain ⟨hi,he⟩ := Warmup.far_majorant hD
  have ht : IntegrableOn (fun z => 20*P*((1+2*log z)/z^2)) (Ioi D) :=
    Integrable.const_mul hi _
  have hu : (∫ z in Ioi D, f z) ≤ 20*P*((3+2*log D)/D) := by
    rw [← he,← integral_const_mul]
    refine setIntegral_mono_on hf.integrableOn ht measurableSet_Ioi ?_
    intro z hz
    have hp : 0 < z := (zero_lt_one.trans_le hD).trans hz
    simpa only [abs_of_pos hp] using hb z (by rw [abs_of_pos hp]; exact hz)
  have hl : (∫ z in Ioi D, f (-z)) ≤ 20*P*((3+2*log D)/D) := by
    rw [← he,← integral_const_mul]
    refine setIntegral_mono_on hf.comp_neg.integrableOn ht measurableSet_Ioi ?_
    intro z hz
    have hp : 0 < z := (zero_lt_one.trans_le hD).trans hz
    simpa only [abs_neg,abs_of_pos hp,neg_sq] using
      hb (-z) (by rw [abs_neg,abs_of_pos hp]; exact hz)
  linarith

namespace Bounded
variable {Y : Family J} {D a : ℝ} (h : Bounded Y D)
include h

lemma balance_tail :
    exterior Y.x Y.b Y.m - 40*(∑ i,Y.m i)*((3+2*log D)/D) ≤
      ∫ z in closedBall 0 D, Y.balance 0 z := by
  have he := truncate h.width (Y.integrable_balance 0)
    (fun _ hz => (h.majorize (le_refl 1) hz).1)
  rwa [Y.integral_balance,zero_mul,sub_zero] at he

lemma score_tail (ha : a ≤ 1) :
    energy Y.x Y.m 1 + a * (exterior Y.x Y.b Y.m - spanLength Y.x Y.b) -
      40*(∑ i,Y.m i)*((3+2*log D)/D) ≤ ∫ z in closedBall 0 D, Y.score a 1 1 z := by
  have he := truncate h.width (Y.integrable_score phaseIdentity phaseMaximum a 1 zero_le_one)
    (fun _ hz => (h.majorize ha hz).2)
  rwa [Y.integral_score phaseIdentity phaseMaximum a 1 zero_le_one,one_mul] at he

end Bounded

lemma dyadic_ge_one (k : ℕ) : 1 ≤ R k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

lemma width_ge_one (k : ℕ) : 1 ≤ width k := one_le_pow₀ (dyadic_ge_one k)

lemma gain_le_one (k : ℕ) : gain k ≤ 1 := by
  rw [gain,div_le_iff₀ (R_pos k),one_mul,R]
  exact_mod_cast (Nat.lt_two_pow_self (n := k)).le

/-- The logarithm costs at most one dyadic scale, leaving ample slack. -/
lemma truncation_size {P w : ℝ} {k : ℕ} (hw : 0 ≤ w) (hP : P ≤ R k * w) :
    40*P*((3+2*log (width k))/width k) ≤ 1000/(R k)^4*w := by
  have hr := R_pos k
  have hd := width_pos k
  have hl := log_nonneg (width_ge_one k)
  have ht : 3+2*log (width k) ≤ 21*R k := by
    rw [width,log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos hr,dyadic_ge_one k]
  calc
    _ ≤ 40*(R k*w)*((21*R k)/width k) := by gcongr
    _ = 840/(R k)^7*w := by unfold width; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div₀ (by norm_num) (by norm_num) (by positivity)
        (pow_le_pow_right₀ (dyadic_ge_one k) (by decide))) hw

end Packet
end WeightedHilbert.Rate
