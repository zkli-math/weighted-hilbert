import WeightedHilbert.BearingScalarFar

/-!
# Looking from either end of a row

Choose the nearer endpoint as the origin and orient the row away
from the observer. On the right we use the reversed indexing,
since the opposite ray at i has index i.rev.
-/
noncomputable section
namespace WeightedHilbert.Bearing.Scalar

variable {k : ℕ} {a μ d t : ℝ} {A : Row k}

def rowPrice (u : Fin k → ℝ) (a o : ℝ) := ∑ i, unitPay a i (u i-o)

structure View (A : Row k) (a t d o : ℝ) (u : Fin k → ℝ) : Prop where
  dist : d/A.h ≤ 1-o
  lo : ∀ i, 1 ≤ u i
  close : ∀ i, |u i - grid k i| ≤ 200000*A.err
  pay : price t (A.passes a t) = rowPrice u a o / A.h
  outside : A.h * A.outside t = response (span A) o

theorem view (hc : Crossing a μ) (h : Sound A) (hd : A.h ≤ d) (ht : away A t t d) :
    ∃ (o : ℝ) (u : Fin k → ℝ), View A a t d o u := by
  have hp := h.hp
  have hp' := hp.trans_le hd
  have he := (passes_eq hc h.active h.hp t).2
  rcases ht with hl|hr
  · let o := (t-A.left)/A.h
    refine ⟨o,fromLeft A,?_,left_ge h,?_,?_,?_⟩
    · unfold o
      rw [le_sub_iff_add_le,← add_div,div_le_iff₀ hp]
      linarith
    · intro i
      exact (left_close h i).trans (by linarith [h.nn])
    · rw [he,rowPrice]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hx : 0 < (A.x i - t)/A.h := div_pos (by linarith [h.lo i]) hp
      rw [signedPay,if_pos hx]
      congr 1
      unfold fromLeft o
      ring
    · have e1 : -o = (A.left-t)/A.h := by unfold o; ring
      have e2 : span A - o = (A.right-t)/A.h := by unfold span o; ring
      rw [Row.outside,response,e1,e2,mul_sub,mul_one_div,mul_one_div,one_div_div,one_div_div]
  · let o := (A.right-t)/A.h
    let u : Fin k → ℝ := fun i => fromRight A i.rev
    refine ⟨o,u,?_,fun i => right_ge h i.rev,?_,?_,?_⟩
    · unfold o
      rw [le_sub_iff_add_le,← add_div,div_le_iff₀ hp]
      linarith
    · intro i
      simpa only [Fin.rev_rev] using right_close h i.rev
    · rw [he,rowPrice]
      congr 1
      refine Fintype.sum_equiv Fin.revPerm _ _ (fun i => ?_)
      have hx : (A.x i - t)/A.h < 0 := div_neg_of_neg_of_pos (by linarith [h.hi i]) hp
      rw [signedPay,if_neg hx.not_gt,if_pos hx]
      change unitPay a i.rev _ = unitPay a i.rev (fromRight A i.rev.rev - o)
      rw [Fin.rev_rev]
      congr 1
      unfold fromRight o
      ring
    · have e1 : -o = (t-A.right)/A.h := by unfold o; ring
      have e2 : span A - o = (t-A.left)/A.h := by unfold span o; ring
      rw [Row.outside,response,e1,e2,mul_sub,mul_one_div,mul_one_div,one_div_div,one_div_div,
        ← neg_sub A.left t,← neg_sub A.right t,div_neg,div_neg]
      ring

variable {u : Fin k → ℝ} {o : ℝ}

lemma row_bound (hc : Crossing a μ) (hk : k = 42 ∨ k = 43)
    (hd : 0 < d) (ho : d ≤ 1-o) (hu : ∀ i, 1 ≤ u i) :
    |rowPrice u a o| ≤ 137600/d^2 := by
  refine (sum_bound hk (show 0 ≤ 3200/d^2 by positivity) (f := fun i =>
    unitPay a i (u i-o)) (fun i => unitPay_bound hc hk _ hd ?_)).trans_eq ?_
  · linarith [hu i]
  · ring

lemma row_change (hc : Crossing a μ) (h : Sound A) (hd : 1 ≤ d) (ho : d ≤ 1-o)
    (hu : ∀ i, 1 ≤ u i) (hx : ∀ i, |u i - grid k i| ≤ 200000*A.err) :
    |rowPrice u a o - modelPrice k a o| ≤ (43*12856*200000) * A.err / d^2 := by
  have hz := h.nn
  unfold rowPrice modelPrice
  refine (sum_change h.active (show 0 ≤ 12856 * (200000*A.err) / d^2 by positivity)
    (fun i => ?_)).trans_eq (by ring)
  refine (unitPay_shift hc h.active i hd (by linarith [hu i]) (by linarith [grid_ge i])).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hx i) (by norm_num)) (sq_nonneg _)

lemma response_shift (h : Sound A) (hd : 2 ≤ d) (ho : d ≤ 1-o) :
    |response (span A) o - response ((k:ℝ)+1) o| ≤ 100000*A.err/d^2 := by
  have h1 : d ≤ span A - o := by linarith [span_ge h]
  have h2 : d ≤ (k:ℝ)+1-o := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [response,response,sub_sub_sub_cancel_left,abs_sub_comm]
  refine (reciprocal (by linarith) h1 h2).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact div_le_div_of_nonneg_right (span_close h) (sq_nonneg _)

theorem row_response (hc : Crossing a μ) (h : Sound A) (hd : 2 ≤ d) (ho : d ≤ 1-o)
    (hu : ∀ i, 1 ≤ u i) (hx : ∀ i, |u i - grid k i| ≤ 200000*A.err) :
    |rowPrice u a o - D a * response (span A) o| ≤
       10^13 * (A.err / d^2 + 1/d^4) := by
  have h1 := abs_le.mp (row_change hc h (show 1 ≤ d by linarith) ho hu hx)
  have h2 := abs_le.mp (model_response hc h.active hd ho)
  have h3 := mul_le_mul (D_bound hc) (response_shift h hd ho) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h3
  have h4 := abs_le.mp h3
  have h5 := div_nonneg h.nn (sq_nonneg d)
  have h6 : 0 ≤ 1/d^4 := by positivity
  simp only [div_eq_mul_inv] at h1 h2 h4 h5 h6 ⊢
  rw [abs_le]
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h4.1,h4.2,h5,h6]

end WeightedHilbert.Bearing.Scalar
