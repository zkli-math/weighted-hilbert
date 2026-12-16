import Arithmetic.TabIntegralOps
import WeightedHilbert.TabIntegralTails
import WeightedHilbert.WarmupArithmetic

/-! Integer bounds for the total contribution of the two tails. -/
noncomputable section
open Real
namespace WeightedHilbert.Tab.IntCheck
open Warmup

private def logTest (n d z : ℕ) : Prop :=
  n * (expDen (8*2^120) 72)^8 ≤ d * (expPart (8*2^120) z 72)^8

private lemma logTest_sound {n d z : ℕ} (hn : 0 < n) (hd : 0 < d)
    (h : logTest n d z) :
    log ((n:ℝ)/d) ≤ (z:ℝ)/2^120 := by
  have hb : 0 < 8*2^120 := by decide
  have ht := expDen_pos hb 72
  have h₀ : (n:ℝ) * (expDen (8*2^120) 72 : ℝ)^8 ≤ d * (expPart (8*2^120) z 72 : ℝ)^8 := by
    unfold logTest at h
    exact_mod_cast h
  rw [Real.log_le_iff_le_exp (by positivity)]
  have hh := pow_le_pow_left₀ (by positivity) (expPart_le hb z 72) 8
  rw [div_pow, ← Real.exp_nat_mul] at hh
  have he : (8:ℕ) * ((z:ℝ)/(↑(8*2^120 : ℕ))) = (z:ℝ)/2^120 := by
    push_cast
    field_simp
    ring
  rw [he] at hh
  refine le_trans ?_ hh
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rwa [mul_comm _ (d:ℝ)]

lemma tailA_bound : nearA + farA ≤ (tailA:ℝ)/N := by
  have h : logTest 110680464442257309696 25 57069477793218899379824510876765338044 := by
    unfold logTest
    decide +kernel
  have hl := logTest_sound (by decide) (by decide) h
  have he : beta * cap^2 = (↑(110680464442257309696:ℕ):ℝ)/↑(25:ℕ) := by
    norm_num [beta, cap]
  rw [nearA, farA, he]
  unfold alpha beta eps cap tailA N
  push_cast at *
  linarith only [hl]

lemma overhead_bound : (nearP + farP) + (nearM + farM) ≤ (overhead:ℝ)/(H*B:ℝ) := by
  have h : logTest 175921860444160000 31121 39030358515522318622281446114019898636 := by
    unfold logTest
    decide +kernel
  have hl := logTest_sound (by decide) (by decide) h
  have he : 1 / (alpha * eps^2) = (↑(175921860444160000:ℕ):ℝ)/↑(31121:ℕ) := by
    norm_num [alpha, eps]
  unfold nearM farM nearP farP
  rw [he]
  unfold eps beta cap overhead H B
  push_cast at *
  linarith only [hl]

end WeightedHilbert.Tab.IntCheck
