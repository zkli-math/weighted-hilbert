import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Analysis.Complex.Basic

/-!
# One modular root suffices

Let f be an integer polynomial vanishing at a real number u and of
degree at most d. To prove the degree of u is d, it suffices to find
a reduction where f is nonzero and has one root of degree at least d.
The content causes no problem. Both factors of any factorization have
nonzero reduction and the one carrying this root has degree d.
-/
noncomputable section
namespace WeightedHilbert.Degree
open Polynomial

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

def LargeDegree (k : Type*) [Field k] [Algebra k E] (x : E) (d : ℕ) : Prop :=
  ∀ g : k[X], g ≠ 0 → aeval x g = 0 → d ≤ g.natDegree

private theorem primitive_irred {x : E} {d : ℕ} (hx : LargeDegree k x d) (hd : 0 < d)
    (f : ℤ[X]) (hc : f.IsPrimitive) (hf : f.natDegree ≤ d)
    (hn : f.map (algebraMap ℤ k) ≠ 0)
    (hz : aeval x (f.map (algebraMap ℤ k)) = 0) : Irreducible f := by
  have hp := hx _ hn hz
  refine ⟨not_isUnit_of_natDegree_pos _ (hd.trans_le (hp.trans natDegree_map_le)), ?_⟩
  have hu : ∀ g h : ℤ[X], f = g*h → aeval x (g.map (algebraMap ℤ k)) = 0 → IsUnit h := by
    intro g h he hroot
    have hne := hn
    rw [he, Polynomial.map_mul] at hne
    have hng : g ≠ 0 := by intro hz'; simp [hz'] at hne
    have hnh : h ≠ 0 := by intro hz'; simp [hz'] at hne
    have hh := hx _ (left_ne_zero_of_mul hne) hroot
    have hlg : d ≤ g.natDegree := hh.trans natDegree_map_le
    have hdeg := hf
    rw [he,natDegree_mul hng hnh] at hdeg
    have hzero : h.natDegree = 0 := by omega
    have heq := eq_C_of_natDegree_eq_zero hzero
    have hunit := (isPrimitive_iff_isUnit_of_C_dvd.mp hc) (h.coeff 0)
      (by rw [← heq, he]; exact dvd_mul_left _ _)
    exact heq.symm ▸ hunit.map C
  intro g h he
  rw [he,Polynomial.map_mul,map_mul] at hz
  rcases mul_eq_zero.mp hz with hg|hh
  · exact Or.inr (hu g h he hg)
  · exact Or.inl (hu h g (he.trans (mul_comm _ _)) hh)

theorem degree_of_modular_root {x : E} {d : ℕ} (hx : LargeDegree k x d) (hd : 0 < d)
    {u : ℝ} (f : ℤ[X]) (hu : aeval u f = 0) (hf : f.natDegree ≤ d)
    (hn : f.map (algebraMap ℤ k) ≠ 0)
    (hz : aeval x (f.map (algebraMap ℤ k)) = 0) : (minpoly ℚ u).natDegree = d := by
  have hdg := ((hx _ hn hz).trans natDegree_map_le).antisymm hf
  have hne : f ≠ 0 := by intro h; simp [h] at hn
  have hnd : f.content ≠ 0 := mt content_eq_zero_iff.mp hne
  have hnp := hn
  rw [eq_C_content_mul_primPart f, Polynomial.map_mul, map_C] at hnp
  have hz' := hz
  rw [eq_C_content_mul_primPart f, Polynomial.map_mul, map_C, map_mul, aeval_C] at hz'
  have hm := (map_ne_zero_iff (algebraMap k E) (algebraMap k E).injective).mpr
    (C_ne_zero.mp (left_ne_zero_of_mul hnp))
  have hr := primitive_irred hx hd _ f.isPrimitive_primPart
    (by rw [natDegree_primPart]; exact hf) (right_ne_zero_of_mul hnp)
    ((mul_eq_zero.mp hz').resolve_left hm)
  have hzero : aeval u (f.primPart.map (algebraMap ℤ ℚ)) = 0 := by
    rw [aeval_map_algebraMap]
    rw [eq_C_content_mul_primPart f,map_mul,aeval_C] at hu
    exact (mul_eq_zero.mp hu).resolve_left (by change (f.content:ℝ) ≠ 0; exact_mod_cast hnd)
  have hri : Irreducible (f.primPart.map (algebraMap ℤ ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast f.isPrimitive_primPart).mp hr
  rw [← minpoly.eq_of_irreducible hri hzero,natDegree_mul_C (inv_ne_zero
    (leadingCoeff_ne_zero.mpr hri.ne_zero)), natDegree_map_eq_of_injective
    (IsFractionRing.injective ℤ ℚ), natDegree_primPart, ← hdg]

end WeightedHilbert.Degree
