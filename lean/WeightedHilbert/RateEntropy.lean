import WeightedHilbert.EntropyError

/-!
# The probability of passing a small set

A set of bounded size cannot exhaust the probability at a point
where its passing exponents are bounded. The inequality below keeps
track of what this says about the density from outside the set.
-/
noncomputable section
open Finset Real
namespace WeightedHilbert.Rate
open Stopping
variable {n : ℕ}

lemma passing (s : Finset (Fin n)) (d k : Fin n → ℝ) (hd : Function.Injective d)
    (hk : ∀ i, 0 < k i) (hbound : ∀ i ∈ s, k i ≤ 100) (hcard : s.card ≤ 85) :
    (∑ i ∈ s, exp (-Stopping.charge univ d k i)) ≤ 1 - exp (-8500) := by
  have hu : ∑ i ∈ s, k i ≤ (8500:ℝ) := by
    refine (sum_le_sum hbound).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have h : (s.card:ℝ) ≤ 85 := by exact_mod_cast hcard
    linarith only [h]
  have hv : exp (-8500) ≤ exp (-(∑ i ∈ s, k i)) := exp_le_exp.mpr (neg_le_neg hu)
  have he := total_probability s d k hd hk
  refine le_trans (b := ∑ i ∈ s, exp (-Stopping.charge s d k i)) ?_ (by linarith only [he,hv])
  apply sum_le_sum
  intro i _
  rw [exp_le_exp, neg_le_neg_iff, Stopping.charge, Stopping.charge]
  refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ s) ?_)
  intro j _ _
  split <;> [exact (hk j).le; exact le_rfl]

lemma young {d p t S : ℝ} (hd : 0 ≤ d) (hp : 0 ≤ p) (hs : 0 ≤ S) :
    t*d ≤ t*(1+t)*(S*p)+(1+t)*(√d-√S*√p)^2 := by
  have h₁ : (√S*√p)^2 = S*p := by rw [mul_pow,sq_sqrt hs,sq_sqrt hp]
  nlinarith only [sq_nonneg (√d-(1+t)*(√S*√p)),sq_sqrt hd,h₁,
    congrArg (fun x => t*x) (sq_sqrt hd),congrArg (fun x => t*x) h₁,
    congrArg (fun x => t^2*x) h₁]

def factorLoss : ℝ := 2 / exp (-8500)^3

lemma factor_pos : 0 < factorLoss := by unfold factorLoss; positivity

lemma receive (s : Finset (Fin n)) (d c : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hc : ∑ i, exp (-c i) ≤ 1) (hp : ∑ i ∈ s, exp (-c i) ≤ 1 - exp (-8500)) :
    ∑ i, d i ≤ factorLoss * (remainder d c + ∑ i ∈ sᶜ, d i) := by
  let t := exp (-8500)
  have ht : 0 < t := exp_pos _
  have ht' : t ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  let S := ∑ i, d i
  have hs : 0 ≤ S := sum_nonneg (fun i _ => hd i)
  let f := fun i => (√(d i) - √S * √(exp (-c i)))^2
  have he : ∑ i ∈ s, f i ≤ remainder d c :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun i _ _ => show 0 ≤ f i from sq_nonneg _)).trans (sum_error d c hd hc)
  have he' : 0 ≤ remainder d c :=
    (sum_nonneg (fun i _ => show 0 ≤ f i from sq_nonneg _)).trans he
  have hk := sum_le_sum (s := s) fun i _ =>
    young (t := t) (hd i) (exp_pos (-c i)).le hs
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum] at hk
  have hb : t * (∑ i ∈ s, d i) ≤ t*(1+t)*(S*(1-t))+(1+t)*remainder d c :=
    hk.trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hs)
      (by positivity)) (mul_le_mul_of_nonneg_left he (by positivity)))
  have heq : (∑ i ∈ s, d i) + (∑ i ∈ sᶜ, d i) = S := sum_add_sum_compl _ d
  change S ≤ 2 / t^3 * _
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hm : 0 ≤ ∑ i ∈ sᶜ, d i := sum_nonneg (fun i _ => hd i)
  linarith only [hb,congrArg (fun v => t*v) heq,
    mul_le_mul_of_nonneg_right ht' he',mul_le_mul_of_nonneg_right ht' hm,hm]

end WeightedHilbert.Rate
