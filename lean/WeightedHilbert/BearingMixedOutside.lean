import WeightedHilbert.BearingMixedCutoff

/-!
# Mixed contribution of another row

The derivative is compared with the full scalar price at every point
between p and q. In the near case there is no twist term.
-/
noncomputable section
open MeasureTheory Set Filter
namespace WeightedHilbert.Bearing.Mixed
variable {k : ℕ} {A : Row k} {a μ p q d s C K : ℝ}

lemma away_at (ha : away A p q d) (hs : s ∈ Icc p q) : away A s s d := by
  rcases ha with h|h
  · left; linarith [hs.2]
  · right; linarith [hs.1]

lemma twist_deriv (hA : Sound A) (hd : 2*A.h ≤ d) (ha : away A s s d) :
    HasDerivAt A.twist (-A.outside s) s := by
  have hp := hA.hp
  let i : Fin k := ⟨0, by have := hA.active;omega⟩
  have hl := hA.lo i
  have hr := hA.hi i
  have h₁ : s-A.left ≠ 0 := by rcases ha with he|he <;> linarith
  have h₂ : A.right-s ≠ 0 := by rcases ha with he|he <;> linarith
  have he := (((hasDerivAt_id' s).sub_const A.left).fun_div
    ((hasDerivAt_id' s).const_sub A.right) h₂).log (div_ne_zero h₁ h₂)
  unfold Row.twist Row.outside
  refine he.congr_deriv ?_
  rw [show A.left-s = -(s-A.left) by ring]
  field_simp
  ring

lemma observation_deriv (a : ℝ) (hA : Sound A) (ha : away A s s d) :
    HasDerivAt (fun z => if 2*A.h ≤ d then -(D a) * A.twist z else 0)
      (if 2*A.h ≤ d then D a * A.outside s else 0) s := by
  by_cases hd : 2*A.h ≤ d
  · simpa only [if_pos hd,neg_mul_neg] using (twist_deriv hA hd ha).const_mul (-(D a))
  · simpa only [if_neg hd] using hasDerivAt_const s (0:ℝ)

lemma expense_nn (hA : Sound A) (d : ℝ) : 0 ≤ expense A d := by
  have := hA.nn
  have := hA.hp
  unfold expense
  positivity

lemma price_nn (hc : Crossing a μ) (hA : Sound A) (s : ℝ) :
    0 ≤ price s (A.passes a s) := by
  refine integral_nonneg fun z => div_nonneg (Finset.sum_nonneg fun i _ => ?_) (sq_nonneg _)
  split_ifs
  · exact (expn_bound hc hA i z).1
  · exact le_rfl

lemma scalar_external (hc : Crossing a μ) (hp : ScalarPrices a μ C) (hA : Sound A)
    (hd : A.h ≤ d) (ha : away A s s d) :
    Paid s (A.passes a s) ∧
    |price s (A.passes a s) - (if 2*A.h ≤ d then D a * A.outside s else 0)| ≤
       4*C*expense A d := by
  obtain ⟨hi,hu,he⟩ := hp.other hA hd ha
  have hC := zero_lt_one.trans_le hp.one
  have hh := hA.hp
  have h₀ := hh.trans_le hd
  refine ⟨hi,?_⟩
  split_ifs with h
  · exact (he h).trans (mul_le_mul_of_nonneg_right (by linarith) (expense_nn hA d))
  rw [sub_zero,abs_of_nonneg (price_nn hc hA _)]
  apply le_trans hu
  have he' := pow_le_pow_left₀ h₀.le (not_le.mp h).le 2
  have hnn := hA.nn
  calc
    _ ≤ 4*C*(A.h^3/d^4) := by
      field_simp
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem outside (hc : Crossing a μ) (hp : ScalarPrices a μ C) (hA : Sound A)
    (hpq : p < q) (hd : A.h ≤ d) (ha : away A p q d)
    (hK : 4*C ≤ K) (hK' : 2408 ≤ K) :
    Integrable (weighted p q (A.passes a p) (A.passes a q)) ∧
    |angle p q (A.passes a p) (A.passes a q) -
       (if 2*A.h ≤ d then D a * A.rotate p q else 0)| ≤
         K * ((q-p) * expense A d + (q-p)^2 * A.h^2 / d^4) := by
  have hd' := hA.hp.trans_le hd
  let E := 2408*(q-p)*A.h^2/d^4 + 4*C*expense A d
  have hbound (s : ℝ) (hs : s ∈ Icc p q) :
      |price s (frozen A a p q) - (if 2*A.h ≤ d then D a * A.outside s else 0)| ≤ E := by
    obtain ⟨hi,he⟩ := scalar_external hc hp hA hd (away_at ha hs)
    exact le_trans (abs_sub_le _ (price s (A.passes a s)) _)
      (add_le_add (frozen_error hc hA hpq hd ha hs hi) he)
  obtain ⟨hi,he⟩ := compare hpq hd' (frozen_int hc hA hpq hd ha)
    (fun _ hs => frozen_support a hA hpq hd ha hs)
    (fun _ hs => observation_deriv a hA (away_at ha hs)) hbound
  have hmain : (if 2*A.h ≤ d then -(D a) * A.twist q else 0) -
      (if 2*A.h ≤ d then -(D a) * A.twist p else 0) =
      (if 2*A.h ≤ d then D a * A.rotate p q else 0) := by
    unfold Row.rotate
    split_ifs <;> ring
  rw [hmain] at he
  refine ⟨hi,he.trans ?_⟩
  have hgap := sub_pos.mpr hpq
  have hn := expense_nn hA d
  calc
    _ = 4*C*((q-p)*expense A d) + 2408*((q-p)^2*A.h^2/d^4) := by unfold E;ring
    _ ≤ _ := by rw [mul_add];gcongr

end WeightedHilbert.Bearing.Mixed
