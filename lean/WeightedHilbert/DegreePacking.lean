import WeightedHilbert.DegreeRadix
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Identities

/-!
# Coefficients and base-B digits

The functions chunk and polynomial are used only in proofs. In the
calculation we handle the integer values, never a list of coefficients.
-/
noncomputable section
namespace WeightedHilbert.Degree.Radix
open Polynomial

def polynomial (d x : ℕ) : ℕ[X] :=
  ∑ j ∈ Finset.range d, C (digit x j) * X^j

def chunk (d k : ℕ) (f : ℕ[X]) : ℕ[X] :=
  ∑ j ∈ Finset.range d, C (f.coeff (j+k)) * X^j

variable {d k x : ℕ} {f : ℕ[X]}

lemma polynomial_coeff (d x j : ℕ) :
    (polynomial d x).coeff j = if j < d then digit x j else 0 := by
  simp only [polynomial,finset_sum_coeff,coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range]

lemma chunk_coeff (d k j : ℕ) (f : ℕ[X]) :
    (chunk d k f).coeff j = if j < d then f.coeff (j+k) else 0 := by
  simp only [chunk,finset_sum_coeff,coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range]

lemma polynomial_eval (hx : x < B^d) : eval B (polynomial d x) = x := by
  rw [← coe_evalRingHom,polynomial,map_sum]
  simp only [map_mul,map_pow,coe_evalRingHom,eval_X,eval_C]
  rw [← pack_sum,pack_digit hx]

lemma chunk_eval (d k : ℕ) (f : ℕ[X]) :
    eval B (chunk d k f) = pack (fun j => f.coeff (j+k)) d := by
  rw [← coe_evalRingHom,chunk,map_sum]
  simp only [map_mul,map_pow,coe_evalRingHom,eval_X,eval_C,pack_sum]

lemma as_chunk (ht : ∀ j, d ≤ j → f.coeff j = 0) :
    f = chunk d 0 f := by
  ext j
  rw [chunk_coeff,add_zero]
  split_ifs with hj
  · rfl
  · exact ht _ (by omega)

lemma recover (ht : ∀ j, d ≤ j → f.coeff j = 0) (hb : ∀ j, f.coeff j < B) :
    polynomial d (eval B f) = f := by
  have he := congrArg (eval B) (as_chunk ht)
  rw [chunk_eval] at he
  ext j
  rw [polynomial_coeff]
  split_ifs with hj
  · rw [he,digit_pack _ (fun _ _ => hb _) hj, add_zero]
  · exact (ht _ (by omega)).symm

lemma split_at (ht : ∀ j, 2*d ≤ j → f.coeff j = 0) :
    f = chunk d 0 f + X^d * chunk d d f := by
  ext j
  rw [coeff_add,chunk_coeff,add_zero,coeff_X_pow_mul',chunk_coeff]
  split_ifs <;> first | omega | rw [Nat.sub_add_cancel (by omega)]; omega | exact (ht j (by omega)).trans (by omega)

lemma fold_eval (ht : ∀ j, 2*d ≤ j → f.coeff j = 0)
    (hb : ∀ j, f.coeff j < B) (c : ℕ) :
    eval B (chunk d 0 f + C c * chunk d d f) = eval B f % B^d + c*(eval B f / B^d) := by
  have h0 : eval B (chunk d 0 f) < B^d := by
    rw [chunk_eval]
    exact pack_lt _ (fun _ _ => hb _)
  have hp : 0 < B^d := pow_pos bpos _
  have he := congrArg (eval B) (split_at ht)
  rw [eval_add,eval_mul,eval_pow,eval_X] at he
  rw [eval_add,eval_mul,eval_C,he,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt h0,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt h0,zero_add]

lemma polynomial_small (hk : k ≤ 160) (hg : good d k x = true) (j : ℕ) :
    (polynomial d x).coeff j < 2^k := by
  rw [polynomial_coeff]
  split_ifs with hj
  · exact good_lt hk hg hj
  · positivity

end WeightedHilbert.Degree.Radix
