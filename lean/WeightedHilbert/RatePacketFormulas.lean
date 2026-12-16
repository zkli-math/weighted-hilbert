import WeightedHilbert.RatePacket
import WeightedHilbert.RateInsertGain

/-!
# Packet estimates in the interval notation of Section 11.4

Here J is the closed ball of radius H about 0. Its length is 2H.
The two signed bounds also hold for the full exterior integral.
-/
noncomputable section
open Set MeasureTheory Metric Real
namespace WeightedHilbert.Rate
open Insertion
namespace Packet
variable {k : ℕ} {a μ C : ℝ} {up : Bool} {Y : State}

/-- The factor log R comes from the number of occupied scales. -/
theorem densityrate (h : Packet a μ C k up Y) (hc : 1 ≤ C) :
    (log (R k) / R k) / (2*log 2*C) ≤
      wt Y / volume.real (closedBall (0:ℝ) (width k)) ∧
    wt Y / volume.real (closedBall (0:ℝ) (width k)) ≤
      C/(2*log 2) * (log (R k) / R k) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hw := width_pos k
  have hp := zero_lt_one.trans_le hc
  have he : log (R k) / R k = log 2 * gain k := by
    rw [gain,R,log_pow]
    ring
  rw [volume_real_closedBall hw.le,he]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h.lower hl.le]
  · rw [div_le_iff₀ (by positivity)]
    exact h.upper.trans_eq (by field_simp)

/-- On each branch the signed difference is comparable with the weight. -/
theorem twosigns (h : Packet a μ C k up Y) (hc : 1 ≤ C) :
    (up = true → wt Y / C ≤ Y.V - spanLength Y.family.x Y.family.b ∧
      Y.V - spanLength Y.family.x Y.family.b ≤ 2 * wt Y) ∧
    (up = false → wt Y / C ≤ spanLength Y.family.x Y.family.b - Y.V ∧
      spanLength Y.family.x Y.family.b - Y.V ≤ C * wt Y) := by
  have hp := zero_lt_one.trans_le hc
  have hv : (∫ z in closedBall 0 (width k), Y.family.balance 0 z) ≤ Y.V := by
    have hi := setIntegral_le_integral (s := closedBall (0:ℝ) (width k))
      (Y.family.integrable_balance 0) (Filter.Eventually.of_forall Y.family.balance_nn)
    rw [Y.family.integral_balance,zero_mul,sub_zero] at hi
    exact hi
  constructor
  · intro hu
    rw [div_le_iff₀' hp]
    exact ⟨(h.rise hu).trans (mul_le_mul_of_nonneg_left (sub_le_sub hv le_rfl) hp.le),
      (sub_le_self _ (show 0 ≤ spanLength _ _ from measureReal_nonneg)).trans
        (exterior_le Y.family.adm Y.family.nn)⟩
  · intro hd
    rw [div_le_iff₀' hp]
    exact ⟨h.fall hd,(sub_le_self _ (exterior_nonneg _ _ Y.family.nn)).trans h.length⟩

/-- Both integrals on the left are restricted to J. -/
theorem rounderror (h : Packet a μ C k up Y) :
    μ * wt Y + a * spanLength Y.family.x Y.family.b - C/(R k)^4 * wt Y ≤
      Insert.windowE Y (width k) + a * Insert.windowV Y (width k) := by
  have he := h.cost
  rw [Insert.window_score h.inside,one_mul] at he
  linarith only [he]

end Packet
end WeightedHilbert.Rate
