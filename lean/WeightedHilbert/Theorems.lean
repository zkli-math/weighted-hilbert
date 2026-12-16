import WeightedHilbert.Core
import Verified

/-!
# The sharp weighted Hilbert inequality

The constant is defined in Crossing. The definition of Inequality in
Statement uses a strictly increasing list, the minimum over every other
point, and the double sum with the diagonal explicitly erased.

The two evaluated tests are Regular.verified and Tab.Data.verified.
Core contains all the implications needed below independently of them.
-/

noncomputable section
open Set ComplexConjugate Finset
namespace WeightedHilbert

theorem sharp : IsLeast {c : ℝ | Works c} answer :=
  optimal_of_checks Regular.verified Tab.Data.verified

theorem sharp_iff (c : ℝ) : Inequality c ↔ answer ≤ c :=
  exact_of_checks Regular.verified Tab.Data.verified c

theorem sharp_constant : IsLeast {c : ℝ | Inequality c} answer :=
  ⟨(sharp_iff _).mpr le_rfl, fun c h => (sharp_iff c).mp h⟩

/-- Theorem 1.1, in the original variables, including strictness. -/
theorem weighted_hilbert (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ) (hx : StrictMono x)
    (u : Fin n → ℂ) (hu : u ≠ 0) :
    ‖∑ i, ∑ j ∈ univ.erase i, conj (u i) * u j / ((x i - x j : ℝ) : ℂ)‖ <
      answer * ∑ i, ‖u i‖^2 / spacing hn x i :=
  Works.strict_explicit sharp.1 hn hx hu

theorem main :
    IsLeast {c : ℝ | Inequality c} answer ∧
    (315811334913780376569 : ℝ) / 10^20 < answer ∧
    answer < 315811334913780376570 / 10^20 :=
  ⟨sharp_constant, answer_decimal⟩

/-- Section 11. The finite-size error has exactly this order. -/
theorem finite_rate :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      c / Real.log N ^ 4 ≤ answer - Rate.finiteConstant N ∧
      answer - Rate.finiteConstant N ≤ C / Real.log N ^ 4 :=
  Rate.rate_of_checks Regular.verified Tab.Data.verified

/-- Theorem 1.2, including the identity of the lengths giving equality. -/
theorem exact :
    IsLeast {c : ℝ | Inequality c} (sInf (envelope '' Ioi 0)) ∧
    IsAlgebraic ℚ answer ∧
    (∃! a : ℝ, 0 < a ∧ envelope a = answer) ∧
    (∃ a : ℝ, 0 < a ∧ |a - Pencil.c| < 1/10^35 ∧ IsAlgebraic ℚ a ∧
      ∀ n : ℕ, 0 < n →
        curve n a ≤ answer ∧ (curve n a = answer ↔ n = 42 ∨ n = 43)) := by
  obtain ⟨a,h⟩ := crossing_exists
  exact ⟨sharp_constant, algebraic_answer, minimax, a, h.pos, h.location, h.algebraic.1,
    lengths_of_checks Regular.verified Tab.Data.verified h⟩

/-- The simultaneous estimate with the exterior and the background terms. -/
theorem sharp_insertion :
    ∃! a : ℝ, 0 < a ∧ Strong a answer := by
  obtain ⟨a,h⟩ := crossing_exists
  exact ⟨a, ⟨h.pos,h.strong sharp.1⟩,fun _ ht => h.parameter ht.1 (Strong.twoBound ht.2)⟩

/-- A direct application to the mean square of a Dirichlet polynomial. -/
theorem dirichlet (s : Finset ℕ) (hs : ∀ j ∈ s, 0 < j) (u : ℕ → ℂ) (T : ℝ) :
    |(∫ t in (0:ℝ)..T, ‖∑ j ∈ s, u j * Complex.exp (Complex.I * t * Real.log j)‖^2) -
      T * ∑ j ∈ s, ‖u j‖^2| ≤ 2*answer*∑ j ∈ s, ((j:ℝ)+1)*‖u j‖^2 :=
  Works.dirichlet_mean_square sharp.1 s hs u T


/-- The same least coefficient in both versions of the weighted large sieve. -/
theorem sieve_constant {τ : ℝ} (ht : τ ∈ Icc (0:ℝ) 1) :
    IsLeast {A : ℝ | 0 < A ∧ Sieve.Primal A τ} (answer/Real.pi) :=
  Sieve.least sharp.1 ht

theorem large_sieve {ι : Type} [Fintype ι] {x b : ι → ℝ}
    (hb : Sieve.NearestMod x b) {N : ℕ} (hn : 0 < N) (a : Fin N → ℂ) :
    (∑ i, ‖∑ k : Fin N,
        a k * Complex.exp (Complex.I * ((2*Real.pi*k.val:ℝ):ℂ) * (x i:ℂ))‖^2 /
          ((N:ℝ)-1+(answer/Real.pi)/b i)) ≤ ∑ k, ‖a k‖^2 :=
  Sieve.large_sieve sharp.1 hb hn a

theorem periodic_constant :
    IsLeast {A : ℝ | 0 < A ∧ Sieve.Periodic A} (answer/Real.pi) :=
  Sieve.periodic_original_least sharp.1

theorem periodic_hilbert {ι : Type} [Fintype ι] {x b : ι → ℝ}
    (hb : Sieve.Circular x b) (u : ι → ℂ) :
    ‖∑ i, ∑ j, conj (u i) * u j / (Real.sin (Real.pi*(x i-x j)):ℂ)‖ +
      ∑ i, ‖u i‖^2 ≤ answer/Real.pi * ∑ i, ‖u i‖^2 / b i :=
  Sieve.cosecant sharp.1 hb u

end WeightedHilbert

