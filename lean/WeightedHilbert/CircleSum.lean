import WeightedHilbert.CircleCopies

/-!
# Repeating the coefficients preserves the normalized boundary form
-/
noncomputable section
open Finset Real ComplexConjugate
open scoped Classical
namespace WeightedHilbert.Sieve.Lift
open Dirichlet
variable {ι : Type} [Fintype ι] {x b : ι → ℝ} {m n : ℕ} {a τ A : ℝ}

private lemma half {x y : ℝ} (h : ratio x y ≠ 1) : (1/(1-ratio x y)).re = 1/2 := by
  have ht : ratio x y ≠ 0 := Complex.exp_ne_zero _
  have he : 1/(1-ratio x y) + conj (1/(1-ratio x y)) = 1 := by
    rw [map_div₀,map_sub,map_one,ratio_conj,← one_div (ratio x y),
      one_sub_div ht,← neg_sub (1:ℂ) _]
    field_simp [sub_ne_zero.mpr h.symm]
    ring
  have hw := congrArg Complex.re he
  rw [Complex.add_re,Complex.one_re,Complex.conj_re] at hw
  linarith only [hw]

omit [Fintype ι] in
lemma diagonal (u : ι → ℂ) (x : ι → ℝ) (a : ℝ) (i : ι) (l s : Fin m) :
    (conj (u i)*u i/(1-ratio (spread x a m (i,l)) (spread x a m (i,s)))).re =
       (if s = l then 0 else mass u i/2) := by
  by_cases h : s = l
  · subst s; simp
  have hne : ratio (spread x a m (i,l)) (spread x a m (i,s)) ≠ 1 := by
    rw [spread_ratio,Ne,div_eq_one_iff_eq (root_ne _ _)]
    exact fun e => h (root_injective _ e)
  rw [if_neg h,← Complex.normSq_eq_conj_mul_self,← mul_one_div _
    (1-ratio _ _),Complex.re_ofReal_mul,half hne,mass,mul_one_div]

omit [Fintype ι] in
lemma sum_over_copies (hb : Circular x b) (a : ℝ) (u : ι → ℂ) (i j : ι) (l : Fin m) :
    (∑ s : Fin m,
       (conj (u i)*u j/(1-ratio (spread x a m (i,l)) (spread x a m (j,s)))).re) =
      (m:ℝ)*(conj (u i)*u j/(1-ratio (x i) (x j))).re +
      (if j = i then (m-1:ℝ)*mass u i/2 else 0) := by
  by_cases h : j = i
  · subst j
    simp_rw [diagonal]
    have e (s : Fin m) : (if s=l then 0 else mass u i/2) =
        mass u i/2 - (if s=l then mass u i/2 else 0) := by split <;> simp
    simp_rw [e]
    simp [sum_sub_distrib]
    ring
  rw [if_neg h,add_zero,← Complex.re_sum]
  have ha := congrArg (fun t : ℂ => conj (u i)*u j*t)
    (row_sum hb a (Ne.symm h) l)
  dsimp only at ha
  rw [mul_sum] at ha
  simp only [mul_one_div] at ha
  rw [ha,show conj (u i)*u j*((m:ℂ)/(1-ratio (x i) (x j))) =
    (m:ℝ)*(conj (u i)*u j/(1-ratio (x i) (x j))) by push_cast;ring,
    Complex.re_ofReal_mul]

lemma repeated (hb : Circular x b) (a : ℝ) (u : ι → ℂ) (m : ℕ) :
    2*remainder (spread x a m) (repeatValues u m) =
      (m:ℝ)^2*(2*remainder x u) + m*(m-1:ℝ)*total u := by
  simp only [remainder,Fintype.sum_prod_type,repeatValues,Complex.re_sum,
    sum_over_copies hb,sum_add_distrib,total]
  simp only [sum_ite_eq',mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_add,← mul_sum,← sum_div]
  ring

end WeightedHilbert.Sieve.Lift
