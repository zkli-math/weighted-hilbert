import WeightedHilbert.CircleDual

/-!
# Comparison with the real-line problem in a larger dimension
-/
noncomputable section
open Finset Real ComplexConjugate Filter
open scoped Classical Topology
namespace WeightedHilbert.Sieve.Fixed
open Dirichlet Rate
variable {r m N : ℕ} {A τ : ℝ} {x b : Fin r → ℝ}

open Lift
def comparison (r m : ℕ) :=
  (1/π+1/m+1/√(m:ℝ))*finiteConstant (m*r) + 1/m

lemma comparison_pos (hr : 2 ≤ r) (hm : 0 < m) : 0 < comparison r m := by
  have hr' : 0 < r := by omega
  have hh := FixedSize.nonneg (show 1 ≤ m*r from Nat.mul_pos hm hr')
  unfold comparison
  positivity

lemma total_le (hb : Circular x b) (u : Fin r → ℂ) : total u ≤ W b u := by
  unfold total W weight
  apply sum_le_sum
  intro i _
  rw [le_div_iff₀ (hb.pos i)]
  simpa using mul_le_mul_of_nonneg_left (hb.unit i) (mass_nonneg u i)

lemma comparison_eq (r : ℕ) (hm : 0 < m) :
    (m:ℝ)^2 * comparison r m = finiteConstant (m*r) * factor m + m := by
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  have he : (m:ℝ)^2 * (1/√(m:ℝ)) = m*√(m:ℝ) := by
    rw [← mul_div_assoc,mul_one,div_eq_iff (by positivity),mul_assoc,← sq,Real.sq_sqrt hp.le,sq]
  have hd : (m:ℝ)^2 * (1/(m:ℝ)) = m := by field_simp
  rw [comparison,mul_add,← mul_assoc,mul_add,mul_add,hd,he,factor]
  ring

lemma upper (hr : 2 ≤ r) (hm : 0 < m) (ht : τ ≤ 1) :
    Boundary r (comparison r m) τ := by
  intro x b hb u
  have he := repeated_bound hb ⟨0,by omega⟩ hm u
  rw [Fintype.card_fin] at he
  have hl := mul_le_mul_of_nonneg_right ht (total_nonneg u)
  have hu := mul_le_mul_of_nonneg_left (total_le hb u) (Nat.cast_nonneg m)
  have ht' := mul_le_mul_of_nonneg_left hl (sq_nonneg (m:ℝ))
  apply (mul_le_mul_iff_right₀ (show 0 < (m:ℝ)^2 by positivity)).mp
  rw [← mul_assoc,comparison_eq _ hm]
  linarith only [he,hu,ht']

end WeightedHilbert.Sieve.Fixed
