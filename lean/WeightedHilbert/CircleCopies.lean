import WeightedHilbert.CircleChord

/-!
# Equal copies of a configuration on the circle
-/
noncomputable section
open Finset Real ComplexConjugate
open scoped Classical
namespace WeightedHilbert.Sieve.Lift
open Dirichlet
variable {ι : Type} [Fintype ι] {x b : ι → ℝ} {m n : ℕ} {a τ A : ℝ}

def spread (x : ι → ℝ) (a : ℝ) (m : ℕ) (z : ι × Fin m) :=
  point (x z.1 - a) z.2

def rad (b : ι → ℝ) (m : ℕ) (z : ι × Fin m) := b z.1 / m

private lemma index_ne {l s : Fin m} (h : l ≠ s) (k : ℤ) :
    (l.val:ℤ)-s.val + k*m ≠ 0 := by
  rcases lt_trichotomy k 0 with hk|hk|hk
  · have h₁ := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega)
      (Int.natCast_nonneg m)
    omega
  · subst k
    simp only [zero_mul,add_zero,sub_ne_zero]
    exact fun e => h (Fin.ext (Int.ofNat_injective e))
  · have h₁ := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega)
      (Int.natCast_nonneg m)
    omega

omit [Fintype ι] in
lemma spread_circular (hb : Circular x b) (a : ℝ) (hm : 0 < m) :
    Circular (spread x a m) (rad b m) := by
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  refine ⟨fun z => div_pos (hb.pos _) hp,fun z =>
    (div_le_one hp).mpr ((hb.unit z.1).trans (by exact_mod_cast hm)),?_⟩
  rintro ⟨i,l⟩ ⟨j,s⟩ h k
  let p := (l.val:ℤ)-s.val + k*m
  have hv : spread x a m (i,l) - spread x a m (j,s) + k =
      (x i - x j + (p:ℝ))/m := by
    simp only [spread,point,p]
    push_cast
    field_simp
    ring
  rw [hv,abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  by_cases he : i = j
  · subst j
    rw [sub_self,zero_add]
    apply (hb.unit i).trans
    have hp' : p ≠ 0 := index_ne (show l ≠ s by exact fun e => h (by rw [e])) k
    exact_mod_cast Int.one_le_abs hp'
  exact hb.sep i j he p

omit [Fintype ι] in
lemma spread_ratio (x : ι → ℝ) (a : ℝ) (i j : ι) (l s : Fin m) :
    ratio (spread x a m (i,l)) (spread x a m (j,s)) =
      root (x j-a) s / root (x i-a) l := ratio_unit _ _

omit [Fintype ι] in
lemma row_sum (hb : Circular x b) (a : ℝ) {i j : ι} (hij : i ≠ j) (l : Fin m) :
    (∑ s : Fin m, 1/(1-ratio (spread x a m (i,l)) (spread x a m (j,s)))) =
      (m:ℂ) / (1-ratio (x i) (x j)) := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) l.isLt
  apply root_sum hm (ratio_ne hb hij)
  · intro s
    rw [spread_ratio,div_pow,root_pow,root_pow,ratio_unit,unit_sub,unit_sub,
      div_div_div_cancel_right₀ (unit_ne a)]
  · intro k hk hk'
    simp_rw [spread_ratio,div_pow]
    rw [← Finset.sum_div,moments _ hk hk',zero_div]

end WeightedHilbert.Sieve.Lift
