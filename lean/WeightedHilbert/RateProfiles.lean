import WeightedHilbert.RatePacketProfiles
import WeightedHilbert.SlopeBoxes

/-!
# Input vectors for the finite construction

The two signs obtained at the crossing say exactly that the first
pattern increases the exterior integral and the second decreases it.
-/
noncomputable section
open ComplexConjugate
namespace WeightedHilbert.Rate
open Regular Mixture
variable {a μ : ℝ} {n : ℕ}

theorem profile (h : Crossing a μ) (hn : n = 42 ∨ n = 43) :
    ProductData a μ (vector n a) ∧ ∀ i, 3 ≤ mass (vector n a) i := by
  have h₁ : 33 ≤ n := by omega
  have h₂ : n ≤ 55 := by omega
  have hq := solves' hn h.test
  have hb (i : Fin n) :=
    Approx.range h₁ h₂ i (Q_masses h₁ h₂ h.test hq i)
  refine ⟨⟨by omega, fun i => (hb i).2.le, ?_, ?_, ?_⟩, fun i => (hb i).1.le⟩
  · rw [sum_vector hn h.test]
    push_cast
    rfl
  · have he : (fun j => conj (vector n a j.rev)) = vector n a := by
      apply Q_injective h₁ h₂ h.test
      funext j
      rw [Q_reflect,hq,Pi.one_apply,Pi.one_apply,map_one]
    intro j
    simpa using (congrFun he j.rev).symm
  · have ht : regularLevel n a = μ := by
      rw [regularLevel,if_pos hn]
      rcases hn with rfl | rfl
      · exact h.left
      · exact h.right
    rw [ht] at hq
    exact Q_cauchy hq

theorem packet_profiles (h : Crossing a μ) : PacketProfiles a μ := by
  obtain ⟨hu,hd⟩ := signs h.test
  rw [speed,lt_div_iff₀ (total_pos (Or.inl rfl) h.test),zero_mul,sub_pos] at hu
  rw [speed,div_lt_iff₀ (total_pos (Or.inr rfl) h.test),zero_mul,sub_neg] at hd
  intro up
  cases up with
  | false =>
    obtain ⟨h₁,h₂⟩ := profile h (Or.inr rfl)
    exact ⟨43,vector 43 a, by decide,h₁,h₂,by simp,fun _ => hd⟩
  | true =>
    obtain ⟨h₁,h₂⟩ := profile h (Or.inl rfl)
    exact ⟨42,vector 42 a, by decide,h₁,h₂,fun _ => hu,by simp⟩

end WeightedHilbert.Rate
