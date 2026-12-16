import WeightedHilbert.BearingMixedOwn
import WeightedHilbert.BearingMixedOutside
import WeightedHilbert.BearingScalar

/-!
# Two mixed integral estimates in Section 5 of the phase note

A common constant is valid for all translated and dilated rows of
the two active lengths and for all admissible exterior distances.
-/
noncomputable section
namespace WeightedHilbert.Bearing

/-- The bound for exterior pairs uses the scalar estimate. The row
containing the pair is compared directly with the exact progression. -/
theorem mixedPrices_of_scalar {a μ C : ℝ} (hc : Crossing a μ) (h : ScalarPrices a μ C) :
    ∃ K, MixedPrices a K := by
  obtain ⟨L,hL,hf⟩ := Mixed.controls hc
  let K := 4500000000*L + 4*C + 2408
  have hC := h.one
  have h₁ : 4500000000*L ≤ K := by unfold K;linarith
  have h₂ : 4*C ≤ K := by unfold K;linarith
  have h₃ : 2408 ≤ K := by unfold K;linarith
  refine ⟨K,by linarith,?_,?_⟩
  · intro k A hA i j hij
    exact Mixed.own hc hA hij (hf hA.active) h₁
  · intro k A p q d hA hpq hd ha
    exact Mixed.outside hc h hA hpq hd ha h₂ h₃

/-- The scalar prices themselves follow from the crossing. -/
theorem mixedPrices_of_crossing {a μ : ℝ} (hc : Crossing a μ) :
    ∃ K, MixedPrices a K := by
  obtain ⟨_,h⟩ := scalarPrices_of_crossing hc
  exact mixedPrices_of_scalar hc h

end WeightedHilbert.Bearing
