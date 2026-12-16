import WeightedHilbert.BearingAnnouncement
import WeightedHilbert.BearingBandSequence

/-!
# The nearby pairs have the opposite sign

Here width means the difference of two indices in the full list.
The sequence theorem permits this width to vary.
-/
noncomputable section
open Filter Topology
namespace WeightedHilbert.Paper
open Bearing

def signed {n : ℕ} (x : Fin n → ℝ) (u : Fin n → ℂ) := (Complex.I * sumOff x u).re

lemma signed_eq {n : ℕ} (x : Fin n → ℝ) (u : Fin n → ℂ) : signed x u = H x u := by
  rw [signed,sumOff,off_diagonal]
  simp only [H,cForm,hilbertSum, Finset.mul_sum, ← mul_div_assoc, ← mul_assoc]

/-- Uniform estimate before choosing the free real parameter t. -/
theorem near_pairs :
    ∃ a C : ℝ, 0 < a ∧ f 42 a = Cstar ∧ f 43 a = Cstar ∧ 0 < C ∧
      ∀ (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ), StrictMono x → ∀ (u : Fin n → ℂ)
        (K : ℕ) (t : ℝ), 1 ≤ K → 0 < t → t ≤ 1 →
        |Band.partialSum x u K - (part 42 hn x u * Band.value 42 a K +
          part 43 hn x u * Band.value 43 a K)| ≤
        C * ((K:ℝ) * t * full hn x u + (Cstar * full hn x u - signed x u) / t^3) := by
  obtain ⟨a,h⟩ := crossing_exists
  obtain ⟨C,hC,hp⟩ := Band.nearPairs_of_checks Regular.verified Tab.Data.verified h
  simp only [f_eq,Cstar_eq,part_eq,full_eq,signed_eq]
  exact ⟨a,C,h.pos,h.left,h.right,hC,fun _ hn _ hx => hp hn hx (nearest_spacing hn hx.injective)⟩

/-- All fixed truncations have negative limits. The estimate is uniform
for a width whose cube times the relative deficit tends to zero. -/
theorem nearby_limit :
    ∃ a : ℝ, 0 < a ∧ f 42 a = Cstar ∧ f 43 a = Cstar ∧
      (-0.6275909926816 < Band.prediction a 42 ∧ Band.prediction a 42 < -0.6275909926812) ∧
      ∀ (N : ℕ → ℕ) (hn : ∀ j, 2 ≤ N j) (x : (j : ℕ) → Fin (N j) → ℝ),
        (∀ j, StrictMono (x j)) → ∀ (u : (j : ℕ) → Fin (N j) → ℂ), (∀ j, u j ≠ 0) →
        ∀ K : ℕ → ℕ, (∀ j, 1 ≤ K j) →
        Tendsto (fun j => (K j : ℝ)^3 *
          ((Cstar * full (hn j) (x j) (u j) - signed (x j) (u j)) / full (hn j) (x j) (u j)))
          atTop (𝓝 0) →
        let S := fun j => Band.partialSum (x j) (u j) (K j) / full (hn j) (x j) (u j)
        Tendsto (fun j => S j - Band.prediction a (K j)) atTop (𝓝 0) ∧
        (∀ᶠ j in atTop, S j < -0.042) ∧
        ((∀ᶠ j in atTop, 42 ≤ K j) → Tendsto S atTop (𝓝 (Band.prediction a 42))) := by
  obtain ⟨a,h⟩ := crossing_exists
  simp only [f_eq,Cstar_eq,full_eq,signed_eq]
  refine ⟨a,h.pos,h.left,h.right,Band.prediction_digits h,?_⟩
  intro N hn x hx u hu K hk he
  have hlim := Band.tracking_of_checks Regular.verified Tab.Data.verified h hn hx
    (fun j => nearest_spacing (hn j) (hx j).injective) hu hk he
  exact ⟨hlim,Band.short_negative h hk hlim,fun hg => Band.full_limit hg hlim⟩

end WeightedHilbert.Paper
