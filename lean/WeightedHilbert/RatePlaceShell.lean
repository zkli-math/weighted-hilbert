import WeightedHilbert.RatePlaceVolume

/-!
# Two sums over separated centres at a single scale

Split at distance 2d. The inner shell has at most 1+4d/δ
centres. Doubling the minimum distance on the remainder gives
a logarithm for exponent one and a uniform bound for exponent four.
-/
noncomputable section
namespace WeightedHilbert.Rate.Placing

variable {I : Type} {S : Finset I}

private theorem near_shell (p : ℕ) (x : ℝ) (t : I → ℝ) {δ d : ℝ}
    (hδ : 0 < δ) (hd : 0 < d)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |t i - t j|)
    (hfar : ∀ i ∈ S, d ≤ |x - t i|) (hnear : ∀ i ∈ S, |x - t i| < 2*d) :
    ∑ i ∈ S, 1 / |x - t i|^p ≤ (4*d+δ)/δ * (1 / d^p) := by
  refine le_trans (Finset.sum_le_sum (s := S) (fun i hi =>
    one_div_le_one_div_of_le (pow_pos hd p) (pow_le_pow_left₀ hd.le (hfar i hi) p))) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hδ).mpr (count_close x t hδ hd hsep hnear))
    (by positivity)

theorem shells (L : ℕ) (x : ℝ) (t : I → ℝ) {δ d : ℝ} (hδ : 0 < δ) (hd : 0 < d)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |t i - t j|)
    (hfar : ∀ i ∈ S, d ≤ |x - t i|) (hnear : ∀ i ∈ S, |x - t i| < 2^L*d) :
    (∑ i ∈ S, 1 / |x - t i|) ≤ 2/d + 4*(L:ℝ)/δ ∧
    (∑ i ∈ S, 1 / |x - t i|^4) ≤ 2/d^4 + 8/(δ*d^3) := by
  induction L generalizing S d with
  | zero =>
    have he : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hu := hnear i hi
      rw [pow_zero, one_mul] at hu
      exact (not_lt_of_ge (hfar i hi)) hu
    rw [he, Finset.sum_empty, Finset.sum_empty]
    constructor <;> positivity
  | succ L ih =>
    let P (i : I) := |x-t i| < 2*d
    let T := S.filter P
    let U := S.filter (fun i => ¬ P i)
    have hT : T ⊆ S := Finset.filter_subset _ _
    have hU : U ⊆ S := Finset.filter_subset _ _
    have inner (p : ℕ) := near_shell p x t hδ hd (S := T)
      (fun i hi j hj => hsep i (hT hi) j (hT hj))
      (fun i hi => hfar i (hT hi)) (fun _ hi => (Finset.mem_filter.mp hi).2)
    have outer := ih (S := U) (d := 2*d) (by positivity)
      (fun i hi j hj => hsep i (hU hi) j (hU hj))
      (fun _ hi => le_of_not_gt (Finset.mem_filter.mp hi).2)
      (fun i hi => by rw [← mul_assoc, ← pow_succ]; exact hnear i (hU hi))
    constructor
    · rw [← Finset.sum_filter_add_sum_filter_not S P]
      have h1 := inner 1
      simp only [pow_one] at h1
      refine (add_le_add h1 outer.1).trans_eq ?_
      push_cast
      field_simp
      ring
    · rw [← Finset.sum_filter_add_sum_filter_not S P]
      refine (add_le_add (inner 4) outer.2).trans ?_
      field_simp
      nlinarith

end WeightedHilbert.Rate.Placing
