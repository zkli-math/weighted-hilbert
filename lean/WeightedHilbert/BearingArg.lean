import WeightedHilbert.BearingArgTransform

/-!
# The relative phase of two nonzero coordinates

Lemma 2.1 of the companion note. A positive factor (x j - x i)⁻¹ in
the transformed residue drops out after normalization. Reflection on
the entire real line gives twice the original integral.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators Classical
namespace WeightedHilbert.Bearing

open Phase

namespace Argument
variable {ι : Type} {x : ι → ℝ} {u : ι → ℂ} {r : ℝ} {i j : ι}

lemma residue (hpq : x i < x j) :
    Complex.I * newCoeff x u r i j = (((x j-x i)⁻¹ : ℝ) : ℂ) * (u j / u i) := by
  have hji : j ≠ i := fun h => hpq.ne (congrArg x h.symm)
  rw [newCoeff,if_neg hji,zero_add,← mul_div_assoc,← mul_assoc,Complex.I_mul_I,
    ← neg_sub (x j) (x i),Complex.ofReal_neg,div_neg,Complex.ofReal_inv]
  ring

lemma coeff_ne (hpq : x i < x j) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    newCoeff x u r i j ≠ 0 := by
  have hn : Complex.I * newCoeff x u r i j ≠ 0 := by
    rw [residue hpq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (inv_ne_zero (sub_pos.mpr hpq).ne')) (div_ne_zero hj hi)
  exact right_ne_zero_of_mul hn

lemma residue_phase (hpq : x i < x j) (hi : u i ≠ 0) :
    Complex.I * conj (unit (Complex.I * newCoeff x u r i j)) =
      Complex.I * unit (u i) * conj (unit (u j)) := by
  rw [residue hpq,unit_mul,unit_real (inv_pos.mpr (sub_pos.mpr hpq)),one_mul,
    unit_div,map_div₀,div_eq_mul_inv,inv_eq_of_mul_eq_one_left (unit_conj hi)]
  ring

end Argument

open Argument

/-- Absolute convergence and the signed phase identity for any two ordered sites. -/
theorem argumentLaw : ArgumentLaw := by
  intro ι inst x u r hx hr hm i j hpq hi hj
  refine ⟨weighted_integrable hx hr hm hpq hi hj,?_⟩
  have he := (normalized_phase (shifted_injective hx i) (transformed_zero_free hx hm hi)
    (coeff_ne hpq hi hj)).2
  rw [integral_paired hx hr hm hpq hi hj,residue_phase hpq hi] at he
  rw [← he]
  congr 1
  ring

end WeightedHilbert.Bearing
