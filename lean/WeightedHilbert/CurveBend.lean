import WeightedHilbert.CurveRemainder
import Mathlib.Analysis.Calculus.LHopital

/-!
# Second order expansion at the balanced parameter

The first derivative vanishes. One application of l'Hôpital's rule to
the difference divided by the square gives the stated second-order
term. The lower supporting lines imply strict positivity.
-/
noncomputable section
open Filter Topology
namespace WeightedHilbert.Mixture

variable {t a μ : ℝ}

theorem average_expansion (h : Crossing a μ) :
    Tendsto (fun t => (average (share a) t - μ)/(t-a)^2)
      (𝓝[≠] a) (𝓝 (bend a/2)) := by
  let f := fun t => average (share a) t - μ
  let g := fun t : ℝ => (t-a)^2
  let dg := fun t : ℝ => 2*(t-a)
  have h₁ : ∀ᶠ t in 𝓝[≠] a, HasDerivAt f (tilt (share a) t) t := by
    filter_upwards [h.near.filter_mono nhdsWithin_le_nhds] with t ht
    exact (average_derivative (share a) ht).sub_const _
  have h₂ (t : ℝ) : HasDerivAt g (dg t) t := by
    have hi : HasDerivAt (fun x : ℝ => x-a) 1 t := (hasDerivAt_id' _).sub_const _
    simpa [Pi.pow_def,g,dg] using hi.pow 2
  have h₃ : ∀ᶠ t in 𝓝[≠] a, dg t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr ht)
  have hf : Tendsto f (𝓝[≠] a) (𝓝 0) := by
    have hc : ContinuousAt f a := ((average_derivative (share a) h.test).sub_const μ).continuousAt
    have h₀ : f a = 0 := by rw [show f a = average (share a) a - μ from rfl,average_eq h,sub_self]
    rw [← h₀]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hg : Tendsto g (𝓝[≠] a) (𝓝 0) := by
    have hc := (h₂ a).continuousAt
    simpa only [show g a = 0 by simp [g]] using hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {a}ᶜ))
  refine HasDerivAt.lhopital_zero_nhdsNE h₁ (Eventually.of_forall h₂) h₃ hf hg ?_
  have hl := hasDerivAt_iff_tendsto_slope.mp (tilt_derivative h.test)
  refine (hl.div_const (2:ℝ)).congr' (Eventually.of_forall fun t => ?_)
  rw [slope_def_field,(share_balances h.test).cancel,sub_zero,div_div,mul_comm (t-a) (2:ℝ)]

theorem bend_pos (h : Crossing a μ) : 0 < bend a := by
  have hh : (1:ℝ)/7 ≤ bend a/2 := by
    apply ge_of_tendsto (average_expansion h)
    filter_upwards [h.near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht'
    rw [le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr (show t ≠ a from ht')))]
    linarith only [average_lower h ht]
  linarith

theorem coefficient_pos (h : Crossing a μ) : 0 < coefficient a :=
  div_pos (pow_pos (slopeGap_pos h.test) _) (mul_pos (by norm_num) (bend_pos h))

end WeightedHilbert.Mixture
