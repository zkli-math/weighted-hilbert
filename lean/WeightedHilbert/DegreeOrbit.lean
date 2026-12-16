import WeightedHilbert.DegreeLift
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Reading a large degree from a single coefficient

If y has d distinct conjugates ζ^i y obtained by powers of Frobenius
and h has degree less than d with nonzero linear coefficient, then
h(y) also has d distinct conjugates.
-/
noncomputable section
namespace WeightedHilbert.Degree
open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] {d : ℕ} {y : F}

lemma orbit_degree (σ : F →ₐ[k] F)
    (hinj : Function.Injective fun i : Fin d => (σ^i.val) y) :
    LargeDegree k y d := by
  classical
  intro f hf hy
  let points := Finset.univ.image (fun i : Fin d => (σ^i.val) y)
  have hs : points.val ⊆ (f.map (algebraMap k F)).roots := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show z ∈ points from hz)
    rw [mem_roots ((Polynomial.map_ne_zero_iff (algebraMap k F).injective).mpr hf),IsRoot.def,
      eval_map,← aeval_def,aeval_algHom_apply,hy,map_zero]
  have h := card_le_degree_of_subset_roots hs
  rw [natDegree_map_eq_of_injective (algebraMap k F).injective,
    show points.card = d by unfold points; rw [Finset.card_image_of_injective _ hinj]; simp] at h
  exact h

lemma scale_coeff (c : k) (f : k[X]) (j : ℕ) :
    (f.comp (C c * X)).coeff j = f.coeff j * c^j := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp,coeff_add,coeff_add,hf,hg,add_mul]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,
      ← mul_assoc,← C_pow, ← C_mul, coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split_ifs with h
    · rw [h]
    · simp

lemma scale_inj {f : k[X]} (hd : f.natDegree < d) (hl : f.coeff 1 ≠ 0)
    (hy : LargeDegree k y d) {a b : k}
    (he : aeval (algebraMap k F a*y) f = aeval (algebraMap k F b*y) f) : a = b := by
  let g := f.comp (C a * X) - f.comp (C b * X)
  have he' : aeval y g = 0 := by
    simp only [g, map_sub,aeval_comp,map_mul,aeval_X,aeval_C,he,sub_self]
  have hd' (t : k) : (f.comp (C t*X)).natDegree ≤ f.natDegree := by
    rw [natDegree_comp]
    simpa using Nat.mul_le_mul_left f.natDegree (natDegree_C_mul_le t X)
  have hg : g.natDegree < d :=
    (natDegree_sub_le _ _).trans_lt ((max_le (hd' a) (hd' b)).trans_lt hd)
  have hzero : g = 0 := by_contra fun h => hg.not_ge (hy g h he')
  have hm := congrArg (fun p : k[X] => p.coeff 1) hzero
  simp only [g,coeff_sub,scale_coeff,pow_one,coeff_zero] at hm
  exact mul_left_cancel₀ hl (sub_eq_zero.mp hm)

lemma scales {σ : F →ₐ[k] F} {r : k} (hs : σ y = algebraMap k F r * y) (i : ℕ) :
    (σ^i) y = algebraMap k F (r^i) * y := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',AlgHom.mul_apply,ih,map_mul,AlgHom.commutes,hs,pow_succ,map_mul,mul_assoc]

lemma degree_scaled {σ : F →ₐ[k] F} {r : k} (hs : σ y = algebraMap k F r * y)
    (hr : Function.Injective fun i : Fin d => r^i.val) (hy : y ≠ 0)
    {f : k[X]} (hd : f.natDegree < d) (hl : f.coeff 1 ≠ 0) :
    LargeDegree k (aeval y f) d := by
  have h := orbit_degree (d := d) (y := y) σ (by
    intro i j he
    simp only [scales hs] at he
    exact hr ((algebraMap k F).injective (mul_right_cancel₀ hy he)))
  apply orbit_degree σ
  intro i j he
  simp only [← aeval_algHom_apply,scales hs] at he
  exact hr (scale_inj hd hl h he)

end WeightedHilbert.Degree
