import WeightedHilbert.BearingScalarMoving

/-!
# Exact prices as sums of functions of the signed distances

Translation, reflection, and dilation are contained in the two passing
integrals for the stopping rule. The passage at the observer's own
site is zero, and the stopping price is independent of the other sites.
-/
noncomputable section
open MeasureTheory
namespace WeightedHilbert.Bearing.Scalar
open Regular Mixture Stopping

variable {k : ℕ} {a μ : ℝ}

def signedPay (a : ℝ) (i : Fin k) (x : ℝ) : ℝ :=
  if 0 < x then unitPay a i x else if x < 0 then unitPay a i.rev (-x) else 0

def stop (a : ℝ) (i : Fin k) := A (plain a i) 1 + A (plain a i.rev) 1

lemma passing_scale (i : Fin k) {d h : ℝ} (hd : 0 < d) (hh : 0 < h) :
    passing (plain a i) (plain a i.rev) (h/d) 1 1 / d =
      unitPay a i (d/h) / h := by
  have he : passing (plain a i) (plain a i.rev) (h/d) 1 1 =
      h/d * J₀ (mass (vector k a)) i (h/d) := by
    simp [passing,forward,backward,J₀,Stopping.k,plain]
  rw [he, unitPay, one_div_div]
  field_simp

lemma plain_pass (hc : Crossing a μ) (hk : k = 42 ∨ k = 43) (i : Fin k)
    (x t : ℝ) {h : ℝ} (hh : 0 < h) :
    Integrable (passCost (plain a i) (plain a i.rev) 1 1 x h t) ∧
      (∫ z, passCost (plain a i) (plain a i.rev) 1 1 x h t z) =
        signedPay a i ((x-t)/h) / h := by
  have hr := plain_good hc hk i
  have hl := plain_good hc hk i.rev
  rcases lt_trichotomy t x with htx|htx|htx
  · have hp := div_pos (sub_pos.mpr htx) hh
    obtain ⟨hi,he⟩ := pass_integral_right hr hl htx hh
    exact ⟨hi,by rw [he,signedPay,if_pos hp,passing_scale i (sub_pos.mpr htx) hh]⟩
  · subst t
    have h0 : passCost (plain a i) (plain a i.rev) 1 1 x h x = fun _ => 0 := by
      funext z; simp [passCost]
    simp [h0,signedPay]
  · have hp := div_neg_of_neg_of_pos (sub_neg.mpr htx) hh
    obtain ⟨hi,he⟩ := pass_integral_left hr hl htx hh
    have e := passing_scale (a := a) i.rev (sub_pos.mpr htx) hh
    rw [Fin.rev_rev] at e
    exact ⟨hi,by rw [he,signedPay,if_neg hp.not_gt,if_pos hp,← neg_div,neg_sub,e]⟩

theorem passes_eq {A : Row k} (hc : Crossing a μ) (hk : k = 42 ∨ k = 43)
    (hh : 0 < A.h) (t : ℝ) :
    Paid t (A.passes a t) ∧
      price t (A.passes a t) = (∑ i, signedPay a i ((A.x i - t)/A.h)) / A.h := by
  have hi (i : Fin k) := plain_pass hc hk i (A.x i) t hh
  have he : (fun z => A.passes a t z / (z-t)^2) = fun z =>
      ∑ i, passCost (plain a i) (plain a i.rev) 1 1 (A.x i) A.h t z := by
    funext z
    simp only [Row.passes,Finset.sum_div,passCost,expn_eq]
  unfold Paid price
  rw [he]
  refine ⟨integrable_finset_sum _ (fun i _ => (hi i).1),?_⟩
  rw [integral_finset_sum _ (fun i _ => (hi i).1), Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => (hi i).2

theorem own_eq {A : Row k} (hc : Crossing a μ) (hk : k = 42 ∨ k = 43)
    (hh : 0 < A.h) (i : Fin k) :
    Paid (A.x i) (A.own a i) ∧
    price (A.x i) (A.own a i) =
      (stop a i + ∑ j, signedPay a j ((A.x j - A.x i)/A.h)) / A.h := by
  obtain ⟨h1,h2⟩ := passes_eq hc hk hh (A.x i)
  obtain ⟨h3,h4⟩ := stop_integral (plain_good hc hk i) (plain_good hc hk i.rev) (A.x i) hh
  have he : (fun z => A.own a i z / (z-A.x i)^2) =
      fun z => stopCost (plain a i) (plain a i.rev) 1 1 (A.x i) A.h z +
        A.passes a (A.x i) z / (z-A.x i)^2 := by
    funext z
    rw [Row.own,add_div,expn_eq,stopCost]
  unfold Paid price at *
  rw [he]
  exact ⟨h3.add h1,by rw [integral_add h3 h1,h4,h2,stop,← add_div]⟩

theorem own_model (hc : Crossing a μ) (hk : k = 42 ∨ k = 43) (i : Fin k) :
    stop a i + (∑ j, signedPay a j (grid k j - grid k i)) =
      2*Real.pi*μ - D a * endWeight k i := by
  let A : Row k := ⟨grid k,1,0,k+1,0⟩
  have h := (own_eq (A := A) hc hk zero_lt_one i).2
  have h' : A.own a i = unitCharge (mass (vector k a)) 0 i := rfl
  rw [h'] at h
  simp only [price,show A.h = 1 from rfl,show A.x = grid k from rfl,div_one] at h
  rw [← h, unit_cost_eq_log (profile_pos hc hk) (profile_reflect hc hk)]
  exact (site_integral (profile_max hc hk) (Rate.profile hc hk).1.solve
    (profile_pos hc hk) i).2

end WeightedHilbert.Bearing.Scalar
