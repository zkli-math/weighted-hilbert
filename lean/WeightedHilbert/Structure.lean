import WeightedHilbert.Padding
import WeightedHilbert.LimitingShare

/-!
# Consequences in the literal normalization of the inequality

These implications take the finite comparisons as hypotheses. The
large calculations are supplied in the two Verified modules. The last
theorem here uses the lower bound only.
-/
noncomputable section
open Filter Topology ComplexConjugate Finset
namespace WeightedHilbert
open Mixture

variable {n m : ℕ} {a : ℝ} {data : Tab.Data.Files} {x : Fin n → ℝ}

/-- The part of the weight on internal regular intervals of length k. -/
def part (k : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ) (u : Fin n → ℂ) : ℝ := by
  classical
  exact ∑ i, if Strings.InteriorLength (spacing hn x) i k then ‖u i‖^2 / spacing hn x i else 0

def full (hn : 2 ≤ n) (x : Fin n → ℝ) (u : Fin n → ℂ) : ℝ := ∑ i, ‖u i‖^2 / spacing hn x i

lemma part_eq (k : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ) (u : Fin n → ℂ) :
    part k hn x u = blockWeight k (spacing hn x) u := by
  simp only [part,blockWeight,mass,Complex.normSq_eq_norm_sq]

lemma full_eq (hn : 2 ≤ n) (x : Fin n → ℝ) (u : Fin n → ℂ) :
    full hn x u = W (spacing hn x) u := by
  simp only [full,W,weight,mass,Complex.normSq_eq_norm_sq]

theorem blocks_of_checks (hr : Regular.verify m = true) (ht : Tab.Data.verify data = true)
    (ha : TestPoint a) (hn : 2 ≤ n) (hx : StrictMono x) (u : Fin n → ℂ) :
    ‖∑ i, ∑ j ∈ univ.erase i, conj (u i) * u j / ((x i - x j : ℝ) : ℂ)‖ ≤
      curve 42 a * part 42 hn x u + curve 43 a * part 43 hn x u +
        tabLevel * (full hn x u - part 42 hn x u - part 43 hn x u) := by
  have hb := nearest_spacing hn hx.injective
  rw [off_diagonal,norm_hilbertSum,part_eq,part_eq,full_eq,split_weight hb.pos]
  refine (nearby_of_checks hr ht ha (by omega) hx hb u).trans_eq ?_
  ring

/-- The limiting statement is uniform in the number of points, which
may vary along the sequence. -/
theorem proportions_of_checks (hr : Regular.verify m = true) (ht : Tab.Data.verify data = true)
    (h : Crossing a answer) (N : ℕ → ℕ) (hn : ∀ k, 2 ≤ N k)
    (x : (k : ℕ) → Fin (N k) → ℝ) (hx : ∀ k, StrictMono (x k))
    (u : (k : ℕ) → Fin (N k) → ℂ) (hu : ∀ k, u k ≠ 0)
    (he : Tendsto (fun k => ‖∑ i, ∑ j ∈ univ.erase i, conj (u k i) * u k j /
      ((x k i - x k j : ℝ) : ℂ)‖ / full (hn k) (x k) (u k)) atTop (𝓝 answer)) :
    Tendsto (fun k => part 42 (hn k) (x k) (u k) / full (hn k) (x k) (u k))
      atTop (𝓝 (share a)) ∧
    Tendsto (fun k => part 43 (hn k) (x k) (u k) / full (hn k) (x k) (u k))
      atTop (𝓝 (1-share a)) := by
  simp only [off_diagonal,norm_hilbertSum,full_eq,part_eq] at he ⊢
  have hs := limiting_share h (fun k => estimates_of_checks hr ht (by have := hn k; omega)
    (hx k) (nearest_spacing (hn k) (hx k).injective) (u k) (hu k)) he
  exact ⟨hs.1,hs.2.1⟩

/-- For large enough N one can beat the uniform bound for valley gaps. -/
theorem eventually_better :
    ∃ n₀, ∀ n ≥ n₀, ∃ (hn : 2 ≤ n) (x : Fin n → ℝ), StrictMono x ∧ ∃ u : Fin n → ℂ,
      tabLevel * full hn x u <
        ‖∑ i, ∑ j ∈ univ.erase i, conj (u i) * u j / ((x i - x j : ℝ) : ℂ)‖ := by
  obtain ⟨a,ha⟩ := crossing_exists
  obtain ⟨n₀,h⟩ := eventually_beats ha.tab_lt
  refine ⟨n₀,fun n hn => ?_⟩
  obtain ⟨hn',x,hx,u,hu⟩ := h n hn
  refine ⟨hn',x,hx,u,?_⟩
  rw [off_diagonal,full_eq]
  exact hu

end WeightedHilbert
