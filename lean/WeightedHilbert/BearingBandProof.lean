import WeightedHilbert.BearingBandIn
import WeightedHilbert.BearingBandOut
import WeightedHilbert.BearingBandSigns

/-!
# A two-term approximation for the short-range sum

Only the total weights of the two lengths enter the approximation.
The error estimate holds simultaneously for all widths.
-/
noncomputable section
open Finset
open scoped Classical
namespace WeightedHilbert.Bearing.Band
open Profile Strings

variable {m n : ℕ} {x b : Fin n → ℝ} {a μ : ℝ} {f : Tab.Data.Files}

lemma collect_length (hp : ∀ i, 0 < b i) (u : Fin n → ℂ) (g : ℕ → ℝ) :
    (∑ B : Block b, weightB u B * g B.len) =
      blockWeight 42 b u * g 42 + blockWeight 43 b u * g 43 := by
  let F (j : Fin n) :=
    (if InteriorLength b j 42 then mass u j / b j else 0) * g 42 +
    (if InteriorLength b j 43 then mass u j / b j else 0) * g 43
  have hsum : (∑ B : Block b, ∑ i, F (B.site i)) = ∑ j, F j := by
    refine (Fintype.sum_sigma (fun p : Σ B : Block b, Fin B.len => F (Block.embed p))).symm.trans ?_
    rw [← sum_image (f := F) (Block.injective hp).injOn]
    apply sum_subset (subset_univ _)
    intro j _ hj
    have h : ¬ ActiveBlock b j := fun h => hj (Polar.covered h)
    rw [active_iff,not_or] at h
    simp only [F,if_neg h.1,if_neg h.2,zero_mul,add_zero]
  rw [blockWeight,blockWeight,sum_mul,sum_mul,← sum_add_distrib]
  refine Eq.trans ?_ hsum
  apply sum_congr rfl
  intro B _
  rw [weightB,sum_mul]
  apply sum_congr rfl
  intro i _
  have h := B.interior i
  rcases B.active with he|he
  · rw [he] at h ⊢
    have h' : ¬ InteriorLength b (B.site i) 43 :=
      fun ht => absurd (h.unique hp ht) (by decide)
    simp only [F,if_pos h,if_neg h',zero_mul,add_zero]
    rfl
  · rw [he] at h ⊢
    have h' : ¬ InteriorLength b (B.site i) 42 :=
      fun ht => absurd (h.unique hp ht) (by decide)
    simp only [F,if_pos h,if_neg h',zero_mul,zero_add]
    rfl

theorem nearPairs_of_checks (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (hc : Crossing a μ) : NearPairs a μ := by
  obtain ⟨C,hC,h₁⟩ := inner hr ht hc
  obtain ⟨D,hD,h₂⟩ := outer hr ht hc
  refine ⟨D+C,add_pos hD hC,?_⟩
  intro n x b hn hx hb u K t hK ht₀ ht₁
  have he : model b u a K = _ := collect_length hb.pos u (fun k => value k a K)
  rw [← he,add_mul]
  refine (abs_sub_le _ (grouped x b u K) _).trans (add_le_add
    (h₂ hn hx hb u K t hK ht₀ ht₁) ((h₁ hn hx hb u K t ht₀ ht₁).trans ?_))
  apply mul_le_mul_of_nonneg_left _ hC.le
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hw := W_nonneg hb.toAdmissible u
  have hd := (Polar.setup hr ht hc hn hx hb).defect_nn u
  exact add_le_add (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ht₀.le hk) hw)
    (div_le_div_of_nonneg_left hd (by positivity) (pow_le_of_le_one ht₀.le ht₁ (by decide)))

end WeightedHilbert.Bearing.Band
