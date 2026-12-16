import WeightedHilbert.RateProductData

/-! The two endpoint profiles for the packet construction in Section 11.4.
The sign of diag n v − (n+1) chooses increase or decrease of the exterior. -/
noncomputable section
namespace WeightedHilbert.Rate

def PacketProfiles (a μ : ℝ) : Prop :=
  ∀ up : Bool, ∃ (n : ℕ) (v : Fin n → ℂ), 0 < n ∧ ProductData a μ v ∧
    (∀ j, 3 ≤ mass v j) ∧
    (up = true → (n:ℝ)+1 < diag n v) ∧
    (up = false → diag n v < (n:ℝ)+1)

end WeightedHilbert.Rate
