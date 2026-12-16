import WeightedHilbert.RatePlaceVolume

/-!
# Greedy placement of all scales

There are exactly 2^(8k-j) copies at spacing 2^j. At each stage
the smallest level left to place excludes at most one quarter
of the admissible interval after all larger levels are placed.
-/
noncomputable section
namespace WeightedHilbert.Rate.Placing

def copies (k j : ℕ) := 2^(8*k-j)
abbrev Blocks (k : ℕ) := Σ j : Fin (k+1), Fin (copies k j)

variable {k : ℕ}

def radius (a : Blocks k) := R a.1

theorem scale (a : Blocks k) : 1 ≤ radius a ∧ radius a ≤ R k :=
  ⟨R_ge_one _,R_mono (Nat.le_of_lt_succ a.1.isLt)⟩

theorem copy_length (j : Fin (k+1)) :
    (copies k j : ℝ) * R j = width k / R k := by
  rw [eq_div_iff (R_pos k).ne']
  unfold copies width R
  push_cast
  rw [← pow_add, ← pow_add, ← pow_mul]
  congr 1
  omega

theorem total_formula (k : ℕ) (f : ℕ → ℝ) :
    ∑ a : Blocks k, radius a * f a.1 = width k / R k * ∑ j : Fin (k+1), f j := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [radius, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, copy_length]

theorem total (k : ℕ) :
    ∑ a : Blocks k, radius a = ((k:ℝ)+1) * width k / R k := by
  have h := total_formula k (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at h
  rw [h]
  ring

theorem cardinal (k : ℕ) : (Fintype.card (Blocks k) : ℝ) ≤ width k := by
  have hs : (Fintype.card (Blocks k) : ℝ) ≤ ∑ a : Blocks k, radius a := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ => (scale (k := k) a).1)
  refine hs.trans ?_
  rw [total, div_le_iff₀ (R_pos k), mul_comm _ (R k)]
  have hk : (k:ℝ)+1 ≤ R k := by
    unfold R
    exact_mod_cast (show k+1 ≤ 2^k from Nat.lt_two_pow_self)
  exact mul_le_mul_of_nonneg_right hk (width_pos _).le

theorem excluded (i : Fin (k+1)) {S : Finset (Blocks k)}
    (hmin : ∀ a ∈ S, i.val ≤ a.1.val) :
    ∑ a ∈ S, D k i a.1 ≤ width k / 8 := by
  let f : ℕ → ℝ := fun j => base k * fade i j
  have h : ∑ a ∈ S, D k i a.1 = ∑ a ∈ S, radius a * f a.1 := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [D, max_eq_right (R_mono (hmin a ha))]
    unfold radius f
    ring
  rw [h]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun a _ _ => mul_nonneg (R_pos _).le (mul_nonneg (base_pos _).le (fade_pos _ _).le))) ?_
  rw [total_formula]
  unfold f
  rw [← Finset.mul_sum, ← mul_assoc]
  have hbase : width k / R k * base k = width k / 256 := by
    rw [base]
    have hp := R_pos k
    field_simp
  rw [hbase]
  exact (mul_le_mul_of_nonneg_left (fade_sum (Nat.le_of_lt_succ i.isLt))
    (div_nonneg (width_pos k).le (by norm_num : (0:ℝ) ≤ 256))).trans_eq (by ring)

private theorem finite_greedy (S : Finset (Blocks k)) :
    ∃ t : Blocks k → ℝ, (∀ a ∈ S, |t a| ≤ width k / 4) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → D k a.1 b.1 ≤ |t a - t b| := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨a,ha,hmin⟩ := S.exists_min_image (fun i => i.1.val) hs
      obtain ⟨u,hu,hsep⟩ := ih (S.erase a) (Finset.erase_ssubset ha)
      have he := excluded a.1 (S := S.erase a) (fun b hb => hmin b (Finset.mem_of_mem_erase hb))
      obtain ⟨x,hx,hx'⟩ := slot u (fun b => D k a.1 b.1) (fun _ => (D_pos _ _ _).le)
        (width_pos k) he
      let t : Blocks k → ℝ := fun b => if b = a then x else u b
      refine ⟨t, ?_, ?_⟩
      · intro b hb
        by_cases h : b = a
        · simpa only [t, if_pos h] using hx
        · simpa only [t, if_neg h] using hu b (Finset.mem_erase.mpr ⟨h,hb⟩)
      · intro b hb c hc hbc
        by_cases hba : b = a
        · subst b
          simpa only [t, if_pos rfl, if_neg hbc.symm] using
            hx' c (Finset.mem_erase.mpr ⟨hbc.symm,hc⟩)
        by_cases hca : c = a
        · subst c
          rw [D_comm, abs_sub_comm]
          simpa only [t, if_pos rfl, if_neg hbc] using
            hx' b (Finset.mem_erase.mpr ⟨hbc,hb⟩)
        simpa only [t, if_neg hba, if_neg hca] using
          hsep b (Finset.mem_erase.mpr ⟨hba,hb⟩) c (Finset.mem_erase.mpr ⟨hca,hc⟩) hbc
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨0,by simp⟩

theorem greedy (k : ℕ) :
    ∃ t : Blocks k → ℝ, (∀ a, |t a| ≤ width k / 4) ∧
      ∀ a b, a ≠ b → D k a.1 b.1 ≤ |t a - t b| := by
  simpa only [Finset.mem_univ, forall_const] using
    (finite_greedy (k := k) Finset.univ)

end WeightedHilbert.Rate.Placing
