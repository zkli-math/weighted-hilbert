import WeightedHilbert.BearingBand

/-!
# A summable kernel at an unmarked observer

On each side of an observer the intervals of lengths b j extending
away from it have disjoint interiors. Their contributions telescope
against the reciprocal distance. The estimate uses all sites, including
those with zero coefficients.
-/
noncomputable section
namespace WeightedHilbert.Bearing.Band.Out
open Finset Profile Strings
open scoped Classical

variable {n : ℕ} {x b : Fin n → ℝ} {i j : Fin n}

private lemma telescope {ι : Type} (s : Finset ι) {D : ℝ} (hD : 0 < D)
    (d r : ι → ℝ) (hd : ∀ i ∈ s, D ≤ d i)
    (hr : ∀ i ∈ s, 0 < r i ∧ r i ≤ d i)
    (hg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d i ≤ d j → d i+r i ≤ d j) :
    (∑ i ∈ s, r i / (d i)^2) ≤ 2/D := by
  induction s using Finset.strongInductionOn generalizing D with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|he
    · rw [he,sum_empty]; positivity
    obtain ⟨i,hi,hmin⟩ := exists_min_image s d he
    obtain ⟨h₁,h₂⟩ := hr _ hi
    have h₃ := hD.trans_le (hd _ hi)
    have hs := ih _ (erase_ssubset hi) (add_pos h₃ h₁)
      (fun j hj => hg i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
        (hmin j (mem_of_mem_erase hj)))
      (fun j hj => hr j (mem_of_mem_erase hj))
      (fun j hj k hk => hg j (mem_of_mem_erase hj) k (mem_of_mem_erase hk))
    rw [← sum_erase_add _ _ hi]
    refine (add_le_add_right hs _).trans (le_trans ?_
      (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hD (hd i hi)))
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h₂ h₁.le]

lemma side (hb : Admissible x b) (i : Fin n) (s : Finset (Fin n))
    (h : ∀ j ∈ s, j ≠ i)
    (he : (∀ j ∈ s, x i ≤ x j) ∨ (∀ j ∈ s, x j ≤ x i)) :
    (∑ j ∈ s, Rate.kernel x b i j) ≤ 2 := by
  have ht : (∑ j ∈ s, b j / |x i-x j|^2) ≤ 2 / b i := by
    refine telescope s (hb.pos i) (fun j => |x i-x j|) b
      (fun j hj => hb.sep i j (h j hj).symm) ?_ ?_
    · intro j hj
      exact ⟨hb.pos j,(hb.sep j i (h j hj)).trans_eq (abs_sub_comm _ _)⟩
    intro j hj k hk hjk hle
    have hs := hb.sep j k hjk
    dsimp only at hle ⊢
    rcases he with he|he
    · rw [abs_of_nonpos (sub_nonpos.mpr (he j hj)),abs_of_nonpos (sub_nonpos.mpr (he k hk))]
        at hle ⊢
      rw [abs_of_nonpos (by linarith only [hle] : x j-x k ≤ 0)] at hs
      linarith only [hs]
    · rw [abs_of_nonneg (sub_nonneg.mpr (he j hj)),abs_of_nonneg (sub_nonneg.mpr (he k hk))]
        at hle ⊢
      rw [abs_of_nonneg (by linarith only [hle] : 0 ≤ x j-x k)] at hs
      linarith only [hs]
  simp only [Rate.kernel,mul_div_assoc,← mul_sum]
  exact (mul_le_mul_of_nonneg_left ht (hb.pos i).le).trans_eq
    (mul_div_cancel₀ _ (hb.pos i).ne')

theorem kernel_sum (hx : StrictMono x) (hb : Admissible x b) (i : Fin n) :
    (∑ j, (Rate.kernel x b i j)^2) ≤ 4 := by
  have hk : ∀ j, (Rate.kernel x b i j)^2 ≤ Rate.kernel x b i j := by
    intro j
    by_cases h : i = j
    · simp [Rate.kernel,h]
    rw [sq]
    exact mul_le_of_le_one_right (Rate.kernel_nn hb i j) (Rate.kernel_le hb h)
  refine (sum_le_sum (fun j _ => hk j)).trans ?_
  rw [← sum_erase_add _ _ (mem_univ i)]
  have hi : Rate.kernel x b i i = 0 := by simp [Rate.kernel]
  rw [hi,add_zero,← sum_filter_add_sum_filter_not _ (fun j => i < j)]
  have hr := side hb i ((univ.erase i).filter (fun j => i < j))
    (fun _ h => ne_of_mem_erase (mem_filter.mp h).1)
    (Or.inl (fun j h => (hx (mem_filter.mp h).2).le))
  have hl := side hb i ((univ.erase i).filter (fun j => ¬i < j))
    (fun _ h => ne_of_mem_erase (mem_filter.mp h).1)
    (Or.inr (fun j h => hx.monotone (not_lt.mp (mem_filter.mp h).2)))
  exact (add_le_add hr hl).trans (by norm_num)

def free (x b : Fin n → ℝ) (u : Fin n → ℂ) (i j : Fin n) :=
  if ActiveBlock b i then 0 else Profile.sizeOf b u i * (Rate.kernel x b i j)^2

lemma free_nn (hb : Admissible x b) (u : Fin n → ℂ) (i j : Fin n) : 0 ≤ free x b u i j := by
  unfold free
  split
  · exact le_rfl
  · exact mul_nonneg (size_nonneg hb.pos u i) (sq_nonneg _)

theorem free_sum (hx : StrictMono x) (hb : Admissible x b) (u : Fin n → ℂ) :
    (∑ i, ∑ j, free x b u i j) ≤ 4 * outside b u := by
  rw [outside,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : ActiveBlock b i
  · simp [free,hi]
  simp only [free,if_neg hi,← mul_sum]
  rw [mul_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left (kernel_sum hx hb i) (size_nonneg hb.pos u i)

end WeightedHilbert.Bearing.Band.Out
