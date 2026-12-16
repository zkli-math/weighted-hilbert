import WeightedHilbert.RatePlaceBounds

/-!
# Uniform packing inequalities

There are k+1 levels and at most 9k distance shells in a level.
The bound for the fourth powers uses the geometric decay in the
difference of levels, independently of the number of shells.
-/
noncomputable section
namespace WeightedHilbert.Rate.Placing

variable {k : ℕ} {t : Blocks k → ℝ}

def layer (a : Blocks k) (j : Fin (k+1)) : Finset (Blocks k) :=
  (Finset.univ.erase a).filter (fun b => b.1 = j)

theorem by_level (hk : 32 ≤ k) (hc : ∀ a, |t a| ≤ width k / 4)
    (hd : ∀ a b, a ≠ b → D k a.1 b.1 ≤ |t a - t b|)
    (a : Blocks k) (j : Fin (k+1)) :
    (∑ b ∈ layer a j, radius b / |t a-t b|) ≤ 10000 * (k:ℝ) / (15/8:ℝ)^k ∧
    (∑ b ∈ layer a j, radius a * radius b ^ 3 / |t a-t b| ^ 4) ≤
      10 / base k ^ 4 * fade a.1 j := by
  have level (b : Blocks k) (hb : b ∈ layer a j) : b.1 = j := (Finset.mem_filter.mp hb).2
  have ha := Nat.le_of_lt_succ a.1.isLt
  have hj := Nat.le_of_lt_succ j.isLt
  have hD : 1 ≤ D k a.1 j := by
    refine le_trans ?_ (D_large hk ha hj)
    linarith [le_max_left (R a.1) (R j), R_ge_one a.1]
  have hsep : ∀ b ∈ layer a j, ∀ c ∈ layer a j, b ≠ c →
      base k * R j ≤ |t b - t c| := by
    intro b hb c hcc hne
    simpa only [level b hb, level c hcc, D_self] using hd b c hne
  have hfar : ∀ b ∈ layer a j, D k a.1 j ≤ |t a-t b| := by
    intro b hb
    have hne := (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).1
    simpa only [level b hb] using hd a b hne.symm
  have hnear : ∀ b ∈ layer a j, |t a-t b| < 2^(9*k) * D k a.1 j := by
    intro b _
    have hpow : (2:ℝ)^(9*k) = width k := by rw [Nat.mul_comm, pow_mul]; rfl
    rw [hpow]
    refine lt_of_lt_of_le ?_ (le_mul_of_one_le_right (width_pos _).le hD)
    linarith [abs_sub (t a) (t b),hc a,hc b,width_pos k]
  obtain ⟨h₁,h₄⟩ := shells (9*k) (t a) t (mul_pos (base_pos _) (R_pos _)) (D_pos _ _ _)
    hsep hfar hnear
  constructor
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₁ (R_pos j).le).trans
      (first_level (by omega) ha hj))
    rw [Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl (fun b hb => by rw [radius, level b hb, mul_one_div]))
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₄
      (mul_nonneg (R_pos a.1).le (pow_nonneg (R_pos j).le 3))).trans (fourth_level _ _ _))
    rw [Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl (fun b hb => by
      rw [radius, radius, level b hb, mul_one_div]))

def firstBound (k : ℕ) : ℝ := 20000 * (k:ℝ)^2 / (15/8:ℝ)^k
def constant : ℝ := 320 * 256 ^ 4

theorem packed (hk : 32 ≤ k) (hc : ∀ a, |t a| ≤ width k / 4)
    (hd : ∀ a b, a ≠ b → D k a.1 b.1 ≤ |t a - t b|) (a : Blocks k) :
    (∑ b ∈ Finset.univ.erase a, radius b / |t a-t b|) ≤ firstBound k ∧
    (∑ b ∈ Finset.univ.erase a, radius a * radius b ^ 3 / |t a-t b| ^ 4) ≤
      constant / R k ^ 4 := by
  have hl := by_level hk hc hd a
  constructor
  · rw [← Finset.sum_fiberwise _ (fun b : Blocks k => b.1)]
    refine le_trans (Finset.sum_le_sum (fun j _ => (hl j).1)) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, firstBound]
    push_cast
    have hkr : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    field_simp
    nlinarith
  · rw [← Finset.sum_fiberwise _ (fun b : Blocks k => b.1)]
    refine le_trans (Finset.sum_le_sum (fun j _ => (hl j).2)) ?_
    rw [← Finset.mul_sum]
    have hb := base_pos k
    refine (mul_le_mul_of_nonneg_left (fade_sum (Nat.le_of_lt_succ a.1.isLt))
      (show 0 ≤ 10 / base k ^ 4 by positivity)).trans_eq ?_
    unfold constant base
    ring

end WeightedHilbert.Rate.Placing
