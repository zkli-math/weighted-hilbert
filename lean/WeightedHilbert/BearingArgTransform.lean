import WeightedHilbert.BearingArgPull

/-!
# Reflection around the second pole

We change variables in an absolutely integrable function. Only then do
we pair its values at w and -w. There is no subtraction of divergent
integrals.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators Classical
namespace WeightedHilbert.Bearing

namespace Argument
open Phase

variable {ι : Type} [Fintype ι] {x : ι → ℝ} {u : ι → ℂ} {r : ℝ} {i j : ι}

def lifted (x : ι → ℝ) (u : ι → ℂ) (r : ℝ) (i j : ι) :=
  pull (x i) (shifted x i j) (weighted (x i) (x j) (logPart x u r i) (logPart x u r j))

lemma lifted_eq (hx : Function.Injective x) (hm : IsPhaseMax x r u)
    (hpq : x i < x j) (hi : u i ≠ 0) (hj : u j ≠ 0)
    {w : ℝ} (hs : ∀ k, shifted x i j + w ≠ shifted x i k) :
    lifted x u r i j w =
      (Real.log (Complex.normSq (cauchy (shifted x i) (newCoeff x u r i) 1
         ((shifted x i j + w : ℝ) : ℂ))) +
       correction (mass u i) (mass u j) (x j-x i) w)/w := by
  let a := shifted x i j
  let z := x i - (a+w)⁻¹
  have hz : mobius (x i) z = a+w := by simp [mobius,z]
  have ho (k : ι) : z ≠ x k := by
    intro he
    exact hs k (hz.symm.trans (by rw [he]; rfl))
  have hd : mobius (x i) z - mobius (x i) (x j) = w := by
    change mobius (x i) z - a = w
    rw [hz,add_sub_cancel_left]
  have hk := pull_kernel hpq (ho i) (ho j)
  rw [hd,hz] at hk
  have h := transformed_boundary hx hm hi ho
  rw [hz] at h
  change kernel (x i) (x j) z *
    near (x i) (x j) (logPart x u r i) (logPart x u r j) z / (a+w)^2 = _
  rw [mul_div_right_comm,hk,near_eq hpq hi hj (ho i) (ho j),hd,logPart,← h,
    one_div,inv_mul_eq_div]

lemma paired_lifted (hx : Function.Injective x) (hm : IsPhaseMax x r u)
    (hpq : x i < x j) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    (fun w => lifted x u r i j w + lifted x u r i j (-w)) =ᵐ[volume]
      paired (cauchy (shifted x i) (newCoeff x u r i) 1) (shifted x i j) := by
  filter_upwards [Phase.ae_off (fun k => shifted x i k - shifted x i j),
    Phase.ae_off (fun k => shifted x i j - shifted x i k)] with w h₁ h₂
  have hs₁ (k : ι) : shifted x i j + w ≠ shifted x i k := by
    intro h
    exact h₁ k (by linarith)
  have hs₂ (k : ι) : shifted x i j + -w ≠ shifted x i k := by
    intro h
    exact h₂ k (by linarith)
  rw [lifted_eq hx hm hpq hi hj hs₁,lifted_eq hx hm hpq hi hj hs₂,
    correction_even,paired]
  ring

theorem integral_paired (hx : Function.Injective x) (hr : 0 ≤ r) (hm : IsPhaseMax x r u)
    (hpq : x i < x j) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    (∫ w, paired (cauchy (shifted x i) (newCoeff x u r i) 1) (shifted x i j) w) =
       2 * angle (x i) (x j) (logPart x u r i) (logPart x u r j) := by
  have ht : Integrable (lifted x u r i j) ∧
      (∫ w, lifted x u r i j w) = angle (x i) (x j) (logPart x u r i) (logPart x u r j) :=
    pull_integral (x i) (shifted x i j) (weighted_integrable hx hr hm hpq hi hj)
  rw [← integral_congr_ae (paired_lifted hx hm hpq hi hj),integral_add ht.1 ht.1.comp_neg,
    integral_neg_eq_self,ht.2,two_mul]

end Argument

end WeightedHilbert.Bearing
