import WeightedHilbert.BearingScalarOwn
import WeightedHilbert.ExteriorProgression
import WeightedHilbert.RateProductScale

/-!
# Price seen from the left of an exact progression

The change of variables for the exterior integral leaves an error
of fifth order. The logarithmic derivative of the rational product
agrees with uniform measure through order three, by reflection.
Here the interval has endpoints 0 and L and the observer is at o.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Bearing.Scalar
open Mixture

variable {k : ℕ} {a μ o d : ℝ}

def response (L o : ℝ) := 1/(-o) - 1/(L-o)
def modelPrice (k : ℕ) (a o : ℝ) := ∑ i : Fin k, unitPay a i (grid k i-o)

lemma response_eq {L : ℝ} (hL : 0 < L) (ho : o < 0) :
    response L o = L / ((-o)*(L-o)) := by
  have h1 : 0 < -o := neg_pos.mpr ho
  have h2 : 0 < L-o := by linarith
  unfold response
  rw [div_sub_div _ _ h1.ne' h2.ne']
  congr 1
  ring

theorem far_speed (hc : Crossing a μ) (hk : k = 42 ∨ k = 43)
    (hd : 900 ≤ d) (ho : d ≤ 1-o) :
    |Exterior.speed (grid k) (vector k a) o - a * response ((k:ℝ)+1) o| ≤
      20000000/d^4 := by
  let c : ℝ := ((k:ℝ)+1)/2
  let t : Unit → ℝ := fun _ => c
  let r : Unit → ℝ := fun _ => 1
  have hc1 : 1 ≤ c := by
    unfold c
    have h : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith
  have hfar : d ≤ c-o := by linarith
  have hsep : 900 * r () ≤ |o-t ()| := by
    change 900 * 1 ≤ |o-c|
    linarith [neg_le_abs (o-c)]
  have hx (j : Fin k) : Rate.sites t r k ((),j) = grid k j := by
    simp only [Rate.sites,Rate.mid,t,r,c]
    ring
  have hf : Rate.factor t r (vector k a) () o = cauchy (grid k) (vector k a) 1 o := by
    simp only [Rate.factor,cauchy,hx,show r () = 1 from rfl,Complex.ofReal_one,one_mul]
  have hs : Rate.second t r (vector k a) () o =
      ∑ i, vector k a i / ((o:ℂ) - grid k i)^2 := by
    simp only [Rate.second,hx,show r () = 1 from rfl,Complex.ofReal_one,one_mul]
  have hu : Rate.charge t r k () o = response ((k:ℝ)+1) o := by
    rw [response_eq (by positivity) (by linarith)]
    simp only [Rate.charge,Rate.len,t,r,c,mul_one]
    congr 1
    ring
  have h := (Rate.Product.fourth (Rate.profile hc hk).1
    (show 0 < r () from zero_lt_one) hsep).2
  rw [hf,hs,hu] at h
  refine h.trans ?_
  change 20000000 * 1^3 / (o-c)^4 ≤ _
  rw [one_pow,mul_one,show (o-c)^4 = (c-o)^4 by ring]
  exact div_le_div_of_nonneg_left (by norm_num) (pow_pos (by linarith) _)
    (pow_le_pow_left₀ (by linarith) hfar _)

lemma mass_upper (hc : Crossing a μ) (hk : k = 42 ∨ k = 43) :
    (∑ i, mass (vector k a) i) ≤ 301 := by
  refine le_trans (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (profile_bounds hc hk i).2)) ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rcases hk with rfl | rfl <;> norm_num

theorem far_price (hc : Crossing a μ) (hk : k = 42 ∨ k = 43)
    (hd : 2 ≤ d) (ho : d ≤ 1-o) :
    |modelPrice k a o / (2*Real.pi) - Exterior.speed (grid k) (vector k a) o| ≤
      90601/d^4 := by
  have hd' : 0 < d := by linarith
  have hp (i : Fin k) : d ≤ grid k i - o := by linarith [grid_ge i]
  have he (i : Fin k) : o < grid k i := by linarith [hp i]
  have hv (i : Fin k) : Exterior.invDist (grid k) o i ≤ 1/d :=
    one_div_le_one_div_of_le hd' (hp i)
  have hmax := profile_max hc hk
  have hm := profile_pos hc hk
  have hi : (∫ r in Ioi (0:ℝ), Exterior.price (grid k) (mass (vector k a)) o r)
      = modelPrice k a o := by
    rw [Exterior.total_price hmax hm (profile_reflect hc hk) 0 he, modelPrice]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [unitPay,one_div_mul_eq_div,div_div,sq]
  obtain ⟨h1,h2⟩ := Exterior.price_far (Regular.grid_order k).injective hmax he
    (one_div_pos.mpr hd') hv
  rw [← hi, abs_of_nonneg h1]
  have hm0 : 0 ≤ ∑ i, mass (vector k a) i :=
    Finset.sum_nonneg fun i _ => (hm i).le
  refine h2.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm0
    (mass_upper hc hk) 2) (by positivity)).trans ?_)
  field_simp
  linarith

theorem response_bound (hk : k = 42 ∨ k = 43) (hd : 2 ≤ d) (ho : d ≤ 1-o) :
    |response ((k:ℝ)+1) o| ≤ 176/d^2 := by
  have h0 : o < 0 := by linarith
  have hd' : 0 < d := by linarith
  have hl : (k:ℝ)+1 ≤ 44 := by rcases hk with rfl | rfl <;> norm_num
  have h1 : d/2 ≤ -o := by linarith
  have h2 : d/2 ≤ (k:ℝ)+1-o := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h3 : (d/2)^2 ≤ (-o)*((k:ℝ)+1-o) := by
    rw [sq]
    exact mul_le_mul h1 h2 (half_pos hd').le (neg_pos.mpr h0).le
  rw [response_eq (by positivity) h0, abs_of_nonneg (div_nonneg
    (by positivity) ((sq_nonneg _).trans h3))]
  refine ((div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (half_pos hd')) h3).trans
    (div_le_div_of_nonneg_right hl (sq_nonneg _))).trans_eq ?_
  ring

theorem model_bound (hc : Crossing a μ) (hk : k = 42 ∨ k = 43)
    (hd : 0 < d) (ho : d ≤ 1-o) :
    |modelPrice k a o| ≤ 137600/d^2 := by
  refine (sum_bound hk (show 0 ≤ 3200/d^2 by positivity) (f := fun i =>
    unitPay a i (grid k i-o)) (fun i => unitPay_bound hc hk _ hd ?_)).trans_eq ?_
  · linarith [grid_ge i]
  · ring

theorem model_response (hc : Crossing a μ) (hk : k = 42 ∨ k = 43)
    (hd : 2 ≤ d) (ho : d ≤ 1-o) :
    |modelPrice k a o - D a * response ((k:ℝ)+1) o| ≤ 10^12/d^4 := by
  have hd' : 0 < d := by linarith
  by_cases hlarge : 900 ≤ d
  · have h₁ := far_price hc hk hd ho
    have h₂ := far_speed hc hk hlarge ho
    let w := response ((k:ℝ)+1) o
    have he : |modelPrice k a o / (2*Real.pi) - a*w| ≤ 20090601/d^4 := by
      refine (abs_sub_le _ (Exterior.speed (grid k) (vector k a) o) _).trans ?_
      exact (add_le_add h₁ h₂).trans_eq (by ring)
    have hpi : |2*Real.pi| ≤ 8 := by rw [abs_of_pos (by positivity)]; linarith [Real.pi_lt_four]
    have hm := mul_le_mul hpi he (abs_nonneg _) (by norm_num)
    rw [← abs_mul,mul_sub,mul_div_cancel₀ _ (show 2 * Real.pi ≠ 0 by positivity),
      ← mul_assoc] at hm
    refine hm.trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h1 := model_bound hc hk hd' ho
    have h2 := mul_le_mul (D_bound hc) (response_bound hk hd ho) (abs_nonneg _) (by norm_num)
    refine (add_le_add h1 h2).trans ?_
    field_simp
    nlinarith [show d^2 ≤ 900^2 from pow_le_pow_left₀ hd'.le (le_of_not_ge hlarge) 2]

end WeightedHilbert.Bearing.Scalar
