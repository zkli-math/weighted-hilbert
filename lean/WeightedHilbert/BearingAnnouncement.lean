import WeightedHilbert.Announcement
import WeightedHilbert.BearingProof

/-!
# The companion statement for the complex coefficients

The deficit has a sign here. For the absolute-value inequality, use the
conjugate coefficients when the original form is negative. The phase
factor is free on each row and the real spacings are never recomputed.
-/
noncomputable section
open Finset
namespace WeightedHilbert.Paper

/-- Theorem 1.1 of the companion note. In position j, numbered from one,
the model vector has the factor exp(-i a log(j/(n+1-j))). -/
theorem phases :
    ∃ a C : ℝ, 0 < a ∧ f 42 a = Cstar ∧ f 43 a = Cstar ∧ 0 < C ∧
    ∀ (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ), StrictMono x → ∀ u : Fin n → ℂ,
      ∃ γ : Profile.Block (b hn x) → ℂ, (∀ B, ‖γ B‖ = 1) ∧
        (∑ B : Profile.Block (b hn x), Bearing.blockError u a B (γ B)) ≤
          C * (Cstar * full hn x u - (Complex.I * sumOff x u).re) := by
  obtain ⟨a,h⟩ := crossing_exists
  obtain ⟨C,hC,hp⟩ := Bearing.phases_of_checks Regular.verified Tab.Data.verified h
  rw [f_eq,f_eq,Cstar_eq]
  refine ⟨a,C,h.pos,h.left,h.right,hC,?_⟩
  intro n hn x hx u
  have he : Complex.I * hilbertSum x u = cForm x u := by
    simp only [cForm, hilbertSum, Finset.mul_sum, ← mul_div_assoc, ← mul_assoc]
  rw [sumOff,off_diagonal,he,full_eq]
  exact hp hn hx (nearest_spacing hn hx.injective) u

end WeightedHilbert.Paper
