import WeightedHilbert.RateImage
import WeightedHilbert.RateTravel

/-!
# A strict quantitative bound for every finite configuration

First work on the compressed configuration where the integral
estimates apply. Then undo the compression and use the phase bound.
The only long computations needed are the same two as for sharpness.
-/
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace WeightedHilbert.Rate
open Strings Stopping Regular Gap
variable {n m : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {a μ : ℝ} {f : Tab.Data.Files}

lemma logCost_lower {N : ℕ} (hN : 2 ≤ N) : 1 ≤ logCost N := by
  have h : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hv := Real.log_le_log (by norm_num) h
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [logCost,div_mul_eq_mul_div,le_div_iff₀ h₂]
  linarith only [hv,h₂]

lemma absorb {A D F V Y L T : ℝ}
    (hA : 0 < A) (hF : 0 ≤ F) (hV : 0 ≤ V) (hY : 0 ≤ Y)
    (hL : 1 ≤ L) (he : T = (1+2*A)*L)
    (hd : Y ≤ D + F + T^4*V)
    (hr : D ≤ A * (F + (T^2*V + L/T*Y))) :
    Y ≤ 2 * (1+A) * T^4 * (F + V) := by
  have hp : 1 ≤ T := he.ge.trans' (one_le_mul_of_one_le_of_one_le (by linarith) hL)
  have ht : 0 < T := by linarith only [hp]
  have hs : A * (L/T) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ ht,he]
    linarith only [hL]
  have h₁ := mul_le_mul_of_nonneg_right (one_le_pow₀ hp (n := 4)) hF
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (by decide : 2 ≤ 4)) hV
  linarith only [hd,hr,h₁,mul_le_mul_of_nonneg_left h₁ hA.le,
    mul_le_mul_of_nonneg_left h₂ hA.le,mul_le_mul_of_nonneg_right hs hY]

def dilation := (1+2*receiptFactor)*(517/Real.log 2)
def cost (K : ℝ) := 2*(1+receiptFactor) * dilation^4 * (10^11 + K)

lemma dilation_pos : 0 < dilation := by
  have h := receiptFactor_pos
  have hh := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold dilation; positivity

lemma cost_pos {K : ℝ} (hK : 0 < K) : 0 < cost K := by
  have h := receiptFactor_pos
  have h' := dilation_pos
  unfold cost; positivity

lemma closed_upper {N : ℕ} {K : ℝ}
    (p : Plan x b u a) (h : Crossing a μ) (hn : n ≤ N) (hN : 2 ≤ N)
    (hx : StrictMono x) (hb : Admissible x b) (hy : p.y = x)
    (hc : RateTravel.travel x b u ≤ K * loss μ x b u) :
    W b u ≤ cost K * Real.log N ^ 4 * loss μ x b u := by
  let T := dilation * Real.log N
  have he : T = (1+2*receiptFactor)*logCost N := by unfold T dilation logCost; ring
  have hL := logCost_lower hN
  have hM := receiptFactor_pos
  have hT : 0 < T := by
    rw [he]
    have h : 0 < logCost N := by linarith only [hL]
    positivity
  have hf := sum_nonneg (s := univ) fun i _ => fee_nn p i
  have hr : ∑ i ∈ keepers x b T, Profile.sizeOf b u i ≤
      receiptFactor * ((∑ i, fee p i) +
        (T^2 * RateTravel.travel x b u + logCost N / T * W b u)) := by
    refine (sum_le_sum (fun i _ => reception p h.test hx hb hy i)).trans ?_
    rw [← mul_sum,sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => fee_nn p i))
      (total_influx hn hN hx hb hT u)) hM.le
  have hh := absorb hM hf (travel_nn hb u) (W_nonneg hb u) hL he (discarded p hb T) hr
  refine hh.trans ((mul_le_mul_of_nonneg_left (add_le_add (fee_sum p h hx hb) hc)
    (by positivity)).trans_eq ?_)
  unfold T cost
  ring

/-- Uniformly over every number of sites from two to N. -/
theorem finite_upper_of_checks (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n N : ℕ} {x b : Fin n → ℝ}, 2 ≤ n → n ≤ N → StrictMono x →
      Nearest x b → ∀ u : Fin n → ℂ, u ≠ 0 →
      c / Real.log N ^ 4 ≤ answer - ‖hilbertSum x u‖ / W b u := by
  obtain ⟨a,h⟩ := crossing_exists
  obtain ⟨K,hK,hc⟩ := RateTravel.crossloss hr ht
  have hp := cost_pos hK
  refine ⟨1/cost K,by positivity,?_⟩
  intro n N x b hn hnN hx hb u hu
  obtain ⟨y,hy,hyb,hyc,he⟩ :=
    Compression.exists_closed phaseIdentity phaseMaximum hx hb (mass_nonneg u)
  obtain ⟨p,hp'⟩ := closed_plan hr ht h.test (by omega) hy hyb hyc u
  have hN := hn.trans hnN
  have hl := Real.log_pos (show (1:ℝ)<N by exact_mod_cast (show 1 < N by omega))
  have h₁ := closed_upper p h hnN hN hy hyb.toAdmissible hp' (hc (by omega) hy hyb hyc u)
  have h₂ := (abs_H_le_energy phaseIdentity phaseMaximum hx.injective u).trans he
  have hw := W_pos hb.toAdmissible hu
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ cost K * Real.log N ^4 by positivity)
  unfold loss at h₁
  rw [norm_hilbertSum]
  field_simp
  linarith only [h₁,h₃]

end WeightedHilbert.Rate
