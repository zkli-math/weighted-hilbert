import WeightedHilbert.StoppingStrict

/-!
# A quantitative logarithm inequality

The elementary bound log x ≤ 2 (√x - 1) controls the error at any
two sites. No lower bound on their actual masses is assumed.
-/
noncomputable section
open Finset Real
namespace WeightedHilbert.Stopping

variable {n : ℕ}

def remainder (d c : Fin n → ℝ) :=
  (∑ i, d i * c i) - (phi (∑ i, d i) - ∑ i, phi (d i))

lemma sqrt_term {d S : ℝ} (hd : 0 ≤ d) (hS : d ≤ S) (c : ℝ) :
    d * log S - phi d + (√d - √S * √(exp (-c)))^2 ≤
      d * c + (S * exp (-c) - d) := by
  have he := (exp_pos (-c)).le
  have hs := hd.trans hS
  rcases hd.eq_or_lt with rfl|hd
  · rw [Real.sqrt_zero,zero_mul,zero_mul,show phi 0 = 0 by simp [phi],sub_zero,
      sub_zero,zero_sub,neg_sq,mul_pow,sq_sqrt hs,sq_sqrt he]
  have hs' := hd.trans_le hS
  have hj := Real.log_le_sub_one_of_pos (div_pos (mul_pos (Real.sqrt_pos.2 hs')
    (Real.sqrt_pos.2 (exp_pos (-c)))) (Real.sqrt_pos.2 hd))
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt hs,Real.log_sqrt he,Real.log_sqrt hd.le,Real.log_exp] at hj
  have h := mul_le_mul_of_nonneg_left hj hd.le
  rw [mul_sub,mul_sub,mul_one,show d * (√S * √(exp (-c)) / √d) = √d * (√S * √(exp (-c))) by
    rw [← mul_div_assoc,div_eq_iff (by positivity : √d ≠ 0)]
    rw [mul_right_comm (√d),← sq, sq_sqrt hd.le]] at h
  unfold phi
  rw [sub_sq,mul_pow (√S),sq_sqrt hd.le,sq_sqrt hs,sq_sqrt he]
  linarith only [h]

theorem sum_error (d c : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hc : (∑ i, exp (-c i)) ≤ 1) :
    (∑ i, (√(d i) - √(∑ j, d j) * √(exp (-c i)))^2) ≤ remainder d c := by
  have hs (i : Fin n) : d i ≤ ∑ j, d j :=
    single_le_sum (f := d) (fun j _ => hd j) (mem_univ i)
  have ht := sum_le_sum (s := univ) fun i _ => sqrt_term (hd i) (hs i) (c i)
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,sum_add_distrib,sum_sub_distrib,
    ← mul_sum] at ht
  have h := mul_le_of_le_one_right (sum_nonneg (s := univ) fun i _ => hd i) hc
  unfold remainder phi
  unfold phi at ht
  linarith only [h,ht]

lemma price_pair {a b P Q S r : ℝ}
    (h₁ : (a-S*P)^2 ≤ r) (h₂ : (b-S*Q)^2 ≤ r)
    (hp : P^2+Q^2 ≤ 1) : (a*Q-b*P)^2 ≤ 2*r := by
  have h := mul_le_of_le_one_left (add_nonneg (sq_nonneg (a-S*P)) (sq_nonneg (b-S*Q))) hp
  have h₃ := sq_nonneg ((a-S*P)*P + (b-S*Q)*Q)
  linarith only [h,h₁,h₂,h₃]

theorem pair_error (d c : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hc : (∑ i, exp (-c i)) ≤ 1) {i j : Fin n} (hij : i ≠ j) :
    (√(d i) * √(exp (-c j)) - √(d j) * √(exp (-c i)))^2 ≤ 2 * remainder d c := by
  have he (k : Fin n) : (√(d k) - √(∑ j, d j) * √(exp (-c k)))^2 ≤ remainder d c :=
    (single_le_sum (s := univ)
      (f := fun i => (√(d i) - √(∑ j, d j) * √(exp (-c i)))^2)
      (fun _ _ => sq_nonneg _) (mem_univ k)).trans (sum_error d c hd hc)
  refine price_pair (he i) (he j) ?_
  rw [sq_sqrt (exp_pos _).le,sq_sqrt (exp_pos _).le]
  have ht := sum_le_sum_of_subset_of_nonneg (f := fun k => exp (-c k))
    (subset_univ ({i,j} : Finset (Fin n))) (fun _ _ _ => (exp_pos _).le)
  rw [sum_pair hij] at ht
  exact ht.trans hc

end WeightedHilbert.Stopping
