import WeightedHilbert.DegreePacking
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Reduction modulo p and Y^d - c

After folding the high d digits we check exact division by p and
a digit bound on the quotient. The latter check excludes carries
between adjacent coefficients when the quotient is multiplied by p.
-/
noncomputable section
namespace WeightedHilbert.Degree.Radix
open Polynomial

def checkZero (p c d x : ℕ) : Bool :=
  let y := x % B^d + c*(x/B^d)
  decide (y % p = 0) && good d 128 (y/p)

variable {p c d : ℕ} {f : ℕ[X]}

lemma bounded_quotient (hp : p < 2^32)
    (ht : ∀ j, d ≤ j → f.coeff j = 0) (hb : ∀ j, f.coeff j < B)
    (he : eval B f % p = 0) (hg : good d 128 (eval B f / p) = true) :
    f = C p * polynomial d (eval B f/p) := by
  let Q := polynomial d (eval B f/p)
  have h1 : ∀ j, d ≤ j → (C p*Q).coeff j = 0 := by
    intro j hj
    simp [Q,polynomial_coeff,not_lt_of_ge hj]
  have h2 : ∀ j, (C p*Q).coeff j < B := by
    intro j
    rw [coeff_C_mul]
    exact (Nat.mul_lt_mul_of_lt_of_lt hp (polynomial_small (by decide) hg j)).trans_le
      (by decide : 2^32 * 2^128 ≤ B)
  have hx : eval B f = eval B (C p*Q) := by
    rw [eval_mul,eval_C, show Q = _ from rfl,polynomial_eval (of_decide_eq_true hg).1]
    have h := Nat.mod_add_div (eval B f) p
    rw [he,zero_add] at h
    exact h.symm
  exact (recover ht hb).symm.trans ((congrArg (polynomial d) hx).trans (recover h1 h2))

lemma fold_bound (hc : c < 2^32) (hb : ∀ j, f.coeff j < 2^112) (j : ℕ) :
    (chunk d 0 f + C c * chunk d d f).coeff j < B := by
  rw [coeff_add,coeff_C_mul,chunk_coeff,chunk_coeff]
  split_ifs
  · have h := Nat.mul_lt_mul_of_lt_of_lt hc (hb (j+d))
    exact (Nat.add_lt_add (hb _) h).trans_le (by decide : 2^112 + 2^32*2^112 ≤ B)
  · simp [bpos]

theorem zero_sound {K : Type*} [Field K] [CharP K p] {y : K} (hy : y^d = (c:K))
    (hp : p < 2^32) (hc : c < 2^32)
    (ht : ∀ j, 2*d ≤ j → f.coeff j = 0) (hb : ∀ j, f.coeff j < 2^112)
    (hz : checkZero p c d (eval B f) = true) :
    aeval y f = 0 := by
  let H := chunk d 0 f + C c * chunk d d f
  have hh : ∀ j, d ≤ j → H.coeff j = 0 := by
    intro j hj
    simp only [H,coeff_add,coeff_C_mul,chunk_coeff,if_neg (not_lt_of_ge hj),mul_zero,add_zero]
  have hb' (j : ℕ) : f.coeff j < B := (hb _).trans_le (by decide)
  simp only [checkZero,← fold_eval ht hb' c,Bool.and_eq_true,decide_eq_true_eq] at hz
  have he : H = C p * polynomial d (eval B H/p) :=
    bounded_quotient hp hh (fold_bound hc hb) hz.1 hz.2
  have hz' : aeval y f = aeval y H := by
    have h := congrArg (aeval y) (split_at ht)
    rw [h,map_add,map_mul,map_pow,aeval_X,hy]
    simp [H]
  rw [hz',he,map_mul,aeval_C]
  change (p:K) * _ = _
  rw [CharP.cast_eq_zero K p,zero_mul]

end WeightedHilbert.Degree.Radix
