import WeightedHilbert.ShareQuadratic

/-!
# The quadratic law in terms of the two real functions
-/
noncomputable section
open Filter Topology
namespace WeightedHilbert.Mixture

theorem second {a : ℝ} (ha : TestPoint a) (p : ℝ) :
    deriv (deriv (average p)) a = deriv (tilt p) a := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [ha.near] with t ht
  exact (average_derivative p ht).deriv

theorem law {a μ : ℝ} {m : ℕ} {data : Tab.Data.Files}
    (h : Crossing a μ) (hr : Regular.verify m = true) (ht : Tab.Data.verify data = true) :
    let ω := share a
    let D := deriv (curve 42) a - deriv (curve 43) a
    let B := deriv (deriv (fun t => ω*curve 42 t+(1-ω)*curve 43 t)) a
    0 < D ∧ 0 < B ∧ Tendsto (fun p => (μ-sInf (boundAt p))/(p-ω)^2)
      (𝓝[≠] ω) (𝓝 (D^2/(2*B))) := by
  dsimp only
  rw [(derivative (Or.inl rfl) h).deriv,(derivative (Or.inr rfl) h).deriv]
  have he : deriv (deriv (fun t => share a*curve 42 t+(1-share a)*curve 43 t)) a =
      bend a := second h.test (share a)
  rw [he]
  exact ⟨slopeGap_pos h.test,bend_pos h,loss_of_checks h hr ht⟩

end WeightedHilbert.Mixture
