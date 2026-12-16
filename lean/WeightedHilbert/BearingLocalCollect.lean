import WeightedHilbert.BearingLocalCost
import WeightedHilbert.BearingLocalLogs
import WeightedHilbert.BearingLocalPrices
import WeightedHilbert.BearingLocalWindows
import WeightedHilbert.BearingLocalSelect

/-!
# Collecting the variable prices

On a selection meeting each block at most once the cost of visiting
other sites grows only logarithmically with the width. First combine
nearby windows and only then remove the selection constraint.
-/
noncomputable section
open Finset
open scoped Classical
namespace WeightedHilbert.Bearing.Band.Local
open Profile Strings

variable {n K : ℕ} {x b r : Fin n → ℝ} {t : ℝ}

theorem collect :
    ∃ C : ℝ, 0 < C ∧ ∀ {n K : ℕ} {x b r : Fin n → ℝ} {t : ℝ},
    1 ≤ K → StrictMono x → Admissible x b → 0 < t → t ≤ 1 →
    Scales x b r (lengthLog K/t^2) →
    ∀ u : Fin n → ℂ, |partialSum x u K - grouped x b u K| ≤
       C * pay b (fun i => site (lengthLog K) t (r i)) u := by
  obtain ⟨A,hA,hp⟩ := prices
  obtain ⟨B,hB,hw⟩ := windows
  obtain ⟨C,hC,hs⟩ := select
  obtain ⟨D,hD,hl⟩ := logs
  refine ⟨C*(B*(A*(1+D))),by positivity,?_⟩
  intro n K x b r t hk hx hb ht ho hr u
  let P (i : Fin n) := site (lengthLog K) t (r i)
  have hL := length_le hk
  have hh (i : Fin n) : 0 < r i := lt_of_lt_of_le zero_lt_one (hr.bounds i).1
  have hP (i) : 0 ≤ P i := by
    have := hh i
    unfold P site factor
    positivity
  let Q (i : Fin n) := A * ((1+D) * P i)
  have hQ (i) : 0 ≤ Q i := mul_nonneg hA.le (mul_nonneg (by positivity) (hP i))
  have hsmall (s : Finset (Fin n)) (h : Single b s) (hc : s.card ≤ 2*K)
      (v : Fin n → ℂ) (hv : OnList v s) : |H x v| ≤ pay b Q v := by
    let c (i : Fin n) := trial (lengthLog K) t (r i)
    have h₀ (i) : 0 < c i := mul_pos (div_pos ht (by linarith only [hL])) (hh i)
    refine (hp hx hb s c h₀ v hv).trans ?_
    rw [show Q = fun i => A * ((1+D) * P i) from rfl,pay_const]
    refine mul_le_mul_of_nonneg_left (pay_mono hb.pos hv fun i hi => ?_) hA.le
    rw [add_mul,one_mul]
    exact add_le_add (stop hL ht (hh i))
      (visit hk ht ho hr hD i (hl hk hx hb hr s h hc i hi))
  have hsel (s) (h : Single b s) (v : Fin n → ℂ) (hv : OnList v s) :
      |partialSum x v K| ≤ pay b (fun i => B * Q i) v := by
    rw [pay_const]
    refine hw hk hx hb s Q hQ (fun w hw' => hsmall w ?_) v hv
    exact fun i hi j hj => h i (hw' hi) j (hw' hj)
  have H := hs hk hx hb (fun i => B * Q i) (fun i => mul_nonneg hB.le (hQ i)) hsel u
  unfold Q at H
  rw [pay_const,pay_const,pay_const] at H
  exact H.trans_eq (by simp only [mul_assoc,P])

lemma allowance {C D W : ℝ} (hk : 1 ≤ K) (ht : 0 < t)
    (hd : 0 ≤ D) :
    t * W + factor (lengthLog K) t * (C * (D + W / (lengthLog K/t^2)^4)) ≤
      (1+C) * (t * W + factor (lengthLog K) t * D) := by
  have hL := length_le hk
  have hp : 0 < lengthLog K := lt_of_lt_of_le zero_lt_one hL
  have he : factor (lengthLog K) t * (W/(lengthLog K/t^2)^4) = t*W := by
    unfold factor; field_simp
  have hf : 0 ≤ factor (lengthLog K) t := by unfold factor; positivity
  linarith only [mul_nonneg hf hd,congrArg (C * ·) he]

lemma paid {C μ : ℝ} {u : Fin n → ℂ} (hk : 1 ≤ K)
    (ht : 0 < t) (hd : 0 ≤ defect x b u μ)
    (h : pay b (fun i => 1/(r i)^4) u ≤
      C * (defect x b u μ + W b u / (lengthLog K/t^2)^4)) :
    pay b (fun i => site (lengthLog K) t (r i)) u ≤
      (1+C) * (t * W b u + factor (lengthLog K) t * defect x b u μ) := by
  have e : pay b (fun i => site (lengthLog K) t (r i)) u =
      t * W b u + factor (lengthLog K) t * pay b (fun i => 1/(r i)^4) u := by
    unfold pay W weight Profile.sizeOf site
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hL := length_le hk
  have hf : 0 ≤ factor (lengthLog K) t := by unfold factor; positivity
  rw [e]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hf)).trans
    (allowance hk ht hd)

end WeightedHilbert.Bearing.Band.Local
