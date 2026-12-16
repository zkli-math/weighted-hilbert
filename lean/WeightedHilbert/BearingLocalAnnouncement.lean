import WeightedHilbert.BearingBandAnnouncement
import WeightedHilbert.BearingLocalSharp

/-!
# The sharp logarithmic range for the sign reversal

The number K of diagonals can be much larger than the length of
any one marked block. The examples in the last theorem show the
fourth power of the logarithm is necessary.
-/
noncomputable section
open Filter Topology
namespace WeightedHilbert.Paper
open Bearing

/-- Uniform estimate before choosing the free real parameter t. -/
theorem local_pairs :
    ∃ a C : ℝ, 0 < a ∧ f 42 a = Cstar ∧ f 43 a = Cstar ∧ 0 < C ∧
      ∀ (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ), StrictMono x → ∀ (u : Fin n → ℂ)
        (K : ℕ) (t : ℝ), 1 ≤ K → 0 < t → t ≤ 1 →
        |Band.partialSum x u K - (part 42 hn x u * Band.value 42 a K +
          part 43 hn x u * Band.value 43 a K)| ≤
        C * (t * full hn x u + Band.Local.lengthLog K ^ 4 *
          (Cstar * full hn x u - signed x u) / t^7) := by
  obtain ⟨a,h⟩ := crossing_exists
  obtain ⟨C,hC,hp⟩ := Band.Local.estimate_of_checks Regular.verified Tab.Data.verified h
  simp only [f_eq,Cstar_eq,part_eq,full_eq,signed_eq]
  exact ⟨a,C,h.pos,h.left,h.right,hC,fun _ hn _ hx u K t hk =>
    hp hk hn hx (nearest_spacing hn hx.injective) u t⟩

/-- All fixed truncations have negative limits. The estimate is uniform
if the fourth power of 1 + log(2K) times the relative deficit tends to zero. -/
theorem local_limit :
    ∃ a : ℝ, 0 < a ∧ f 42 a = Cstar ∧ f 43 a = Cstar ∧
      (-0.6275909926816 < Band.prediction a 42 ∧ Band.prediction a 42 < -0.6275909926812) ∧
      ∀ (N : ℕ → ℕ) (hn : ∀ j, 2 ≤ N j) (x : (j : ℕ) → Fin (N j) → ℝ),
        (∀ j, StrictMono (x j)) → ∀ (u : (j : ℕ) → Fin (N j) → ℂ), (∀ j, u j ≠ 0) →
        ∀ K : ℕ → ℕ, (∀ j, 1 ≤ K j) →
        Tendsto (fun j => Band.Local.lengthLog (K j)^4 *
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
  have hlim := Band.Local.tracking Regular.verified Tab.Data.verified h hn hx
    (fun j => nearest_spacing (hn j) (hx j).injective) hu hk he
  exact ⟨hlim,Band.short_negative h hk hlim,fun hg => Band.full_limit hg hlim⟩

/-- The least possible relative deficit under a nonnegative
truncation of width K has order (1 + log(2K))^(-4). -/
theorem nonnegative_truncation :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ), StrictMono x →
        ∀ (u : Fin n → ℂ) (K : ℕ), 1 ≤ K → 0 ≤ Band.partialSum x u K →
          c * full hn x u ≤ (1 + Real.log (2*(K:ℝ)))^4 *
            (Cstar * full hn x u - signed x u)) ∧
      ∀ (K : ℕ) (hk : 2 ≤ K), ∃ (x : Fin K → ℝ) (u : Fin K → ℂ), StrictMono x ∧
        u ≠ 0 ∧ 0 ≤ Band.partialSum x u K ∧
        (1 + Real.log (2*(K:ℝ)))^4 * (Cstar * full hk x u - signed x u) ≤ C * full hk x u := by
  obtain ⟨a,h⟩ := crossing_exists
  obtain ⟨c,hc,lo⟩ := Band.Local.obstruction_of_checks Regular.verified Tab.Data.verified h
  obtain ⟨C,hC,hi⟩ := Band.Local.sharp
  simp only [full_eq,signed_eq,Cstar_eq]
  refine ⟨c,C,hc,hC,fun _ hn _ hx u _ hk => lo hk hn hx (nearest_spacing hn hx.injective) u,?_⟩
  intro K hk
  obtain ⟨x,d,u,hx,hd,hu,hs,he⟩ := hi K hk
  refine ⟨x,u,hx,hu,hs,?_⟩
  rw [hd.spacing_eq hk]
  exact he

end WeightedHilbert.Paper
