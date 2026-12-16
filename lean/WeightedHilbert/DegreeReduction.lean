import WeightedHilbert.DegreeLift
import Mathlib.Algebra.QuadraticAlgebra

/-!
# Reducing a real zero of a Gaussian integer polynomial

If Q(u)=0 for real u, then both component polynomials vanish at u.
Their integer combination Re Q + s Im Q specializes to Q modulo any
prime where s is a square root of minus one.
-/
noncomputable section
namespace WeightedHilbert.Degree
open Polynomial

abbrev GI := QuadraticAlgebra ℤ (-1) 0

variable {R : Type*} [CommRing R]

def atI (e : R) (he : e^2 = -1) : GI →+* R where
  toFun a := a.re + (a.im:R)*e
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' _ _ := by simp; ring
  map_mul' _ _ := by
    simp
    ring_nf
    rw [he]
    ring

def combine (s : ℤ) (f : GI[X]) : ℤ[X] :=
  f.sum (fun i a => monomial i (a.re + s*a.im))

lemma coeff_combine (s : ℤ) (f : GI[X]) (i : ℕ) :
    (combine s f).coeff i = (f.coeff i).re + s * (f.coeff i).im := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : combine s (p+q) = combine s p + combine s q := by
      refine sum_add_index p q (fun i a : _ => monomial i (a.re + s*a.im)) ?_ ?_
      · intro i
        simp
      · intro i a b
        simp [mul_add]
        abel
    rw [h,coeff_add,coeff_add,hp,hq]
    simp
    ring
  | monomial j a =>
    rw [combine, sum_monomial_index _ _ (by simp), coeff_monomial, coeff_monomial]
    split_ifs <;> simp

lemma combine_le (s : ℤ) (f : GI[X]) : (combine s f).natDegree ≤ f.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  simp [coeff_combine,coeff_eq_zero_of_natDegree_lt hn]

lemma map_combine (s : ℤ) (f : GI[X]) (he : (s:R)^2 = -1) :
    (combine s f).map (algebraMap ℤ R) = f.map (atI (s:R) he) := by
  ext i
  rw [coeff_map,coeff_map,coeff_combine]
  change (((f.coeff i).re + s * (f.coeff i).im : ℤ) : R) = _
  simp [atI, mul_comm]

private def projection (s : ℤ) : ℂ →+ ℝ where
  toFun z := z.re + s*z.im
  map_zero' := by simp
  map_add' a b := by simp; ring

lemma combine_real {u : ℝ} {f : GI[X]}
    (hz : eval₂ (atI Complex.I Complex.I_sq) (u:ℂ) f = 0) (s : ℤ) :
    aeval u (combine s f) = 0 := by
  have he := congrArg (projection s) hz
  rw [map_zero,eval₂_eq_sum_range,map_sum] at he
  refine Eq.trans ?_ he
  rw [as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (combine_le s f)),map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow,aeval_X,aeval_C, coeff_combine]
  simp [projection,atI,← Complex.ofReal_pow]
  ring

end WeightedHilbert.Degree
