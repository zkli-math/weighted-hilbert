import WeightedHilbert.BalancedPair

/-!
# Sharpness for one prescribed share

An exact cancellation of the slopes turns into the balance condition
needed by the two-piece construction. The sharp example can use just
one template at all scales.
-/
noncomputable section
namespace WeightedHilbert.Mixture
open Insertion

variable {n : ℕ} {t p c : ℝ}

theorem energy_at (hn : n = 42 ∨ n = 43) (ht : TestPoint t) :
    curve n t * total n t - t*(diag n (vector n t) - ((n:ℝ)+1)) ≤
      energy (grid n) (mass (vector n t)) 1 := by
  have he := phase_le_energy phaseIdentity phaseMaximum
    (grid_admissible n).injective (vector n t) (r := 1) zero_le_one
  have hs : (∑ i, vector n t i).re = t*((n:ℝ)+1) := by rw [sum_vector hn ht]; simp
  rw [phase,hs,one_pow] at he
  rw [value_at hn ht]
  linarith only [he]

theorem Balanced.example (h : Balanced p t) (hc : c < average p t) :
    ProportionalExample p c := by
  let u := vector 42 t
  let v := vector 43 t
  let r := p / total 42 t
  let q := (1-p) / total 43 t
  have hu := total_pos (Or.inl rfl) h.point
  have hv := total_pos (Or.inr rfl) h.point
  have hr := div_pos h.inside.1 hu
  have hq := div_pos (sub_pos.mpr h.inside.2) hv
  have hp : r * total 42 t = p := div_mul_cancel₀ _ hu.ne'
  have hp' : q * total 43 t = 1-p := div_mul_cancel₀ _ hv.ne'
  have hb : r * diag 42 u + q * diag 43 v = r*43 + q*44 := by
    have he := h.cancel
    norm_num [tilt,speed] at he
    unfold r q u v
    rw [div_eq_mul_inv,div_eq_mul_inv]
    simp only [div_eq_mul_inv] at he
    linarith only [he]
  refine balanced_pair (u := u) (v := v) hr hq hp hp' hb (hc.trans_le ?_)
  have h₁ := mul_le_mul_of_nonneg_left (energy_at (Or.inl rfl) h.point) hr.le
  have h₂ := mul_le_mul_of_nonneg_left (energy_at (Or.inr rfl) h.point) hq.le
  change r * _ ≤ _ at h₁
  change q * _ ≤ _ at h₂
  norm_num at h₁ h₂
  unfold average
  unfold u v at *
  linarith only [h₁,h₂,congrArg (fun x => curve 42 t*x) hp,
    congrArg (fun x => curve 43 t*x) hp',congrArg (fun x => t*x) hb]

theorem share_example {a μ : ℝ} (h : Crossing a μ) (hc : c < μ) :
    ProportionalExample (share a) c := by
  apply (share_balances h.test).example
  rw [average,h.left,h.right]
  linarith only [hc]

end WeightedHilbert.Mixture
