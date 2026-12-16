import WeightedHilbert.RateBase

/-!
# Separation distances for dyadic progressions

At levels i and j the proposed distance is the larger radius times
R/256 and a geometric factor. Its eighth power dominates the eighth
power of the distance in (placed). This avoids fractional powers
throughout the packing argument.
-/
noncomputable section
namespace WeightedHilbert.Rate.Placing

def gap (i j : ℕ) := i - j + (j - i)
def fade (i j : ℕ) : ℝ := (15/16:ℝ)^gap i j
def base (k : ℕ) : ℝ := R k / 256
def D (k i j : ℕ) : ℝ := base k * max (R i) (R j) * fade i j

theorem base_pos (k : ℕ) : 0 < base k := div_pos (R_pos k) (by norm_num)
theorem fade_pos (i j : ℕ) : 0 < fade i j := by unfold fade; positivity
theorem fade_le_one (i j : ℕ) : fade i j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)
theorem fade_comm (i j : ℕ) : fade i j = fade j i := by
  unfold fade gap
  rw [add_comm]
theorem D_pos (k i j : ℕ) : 0 < D k i j :=
  mul_pos (mul_pos (base_pos k) ((R_pos i).trans_le (le_max_left _ _))) (fade_pos i j)
theorem D_comm (k i j : ℕ) : D k i j = D k j i := by
  unfold D
  rw [max_comm, fade_comm]
theorem D_self (k i : ℕ) : D k i i = base k * R i := by simp [D, fade, gap]

theorem R_mono {i j : ℕ} (h : i ≤ j) : R i ≤ R j :=
  pow_le_pow_right₀ (by norm_num) h
theorem R_ge_one (i : ℕ) : 1 ≤ R i := one_le_pow₀ (by norm_num)

private theorem fade_lower_aux {i j : ℕ} (h : i ≤ j) : R i ≤ R j * fade i j ^ 8 := by
  have hpow : 1 ≤ (2 * (15/16:ℝ)^8)^(j-i) := one_le_pow₀ (by norm_num)
  have hh := mul_le_mul_of_nonneg_left hpow (R_pos i).le
  rw [mul_pow, ← pow_mul, mul_comm 8 (j-i), pow_mul, ← mul_assoc, mul_one] at hh
  have hr : R i * 2^(j-i) = R j := by
    unfold R
    rw [← pow_add, Nat.add_sub_of_le h]
  rw [hr] at hh
  simpa only [fade, gap, Nat.sub_eq_zero_of_le h, zero_add] using hh

theorem fade_lower (i j : ℕ) :
    min (R i) (R j) ≤ max (R i) (R j) * fade i j ^ 8 := by
  rcases le_total i j with h | h
  · rw [min_eq_left (R_mono h), max_eq_right (R_mono h)]
    exact fade_lower_aux h
  · rw [min_eq_right (R_mono h), max_eq_left (R_mono h), fade_comm]
    exact fade_lower_aux h

theorem placed_power (k i j : ℕ) :
    base k ^ 8 * max (R i) (R j) ^ 7 * min (R i) (R j) ≤ D k i j ^ 8 := by
  have hm : 0 < max (R i) (R j) := (R_pos i).trans_le (le_max_left _ _)
  have hb := base_pos k
  exact (mul_le_mul_of_nonneg_left (fade_lower i j)
    (show 0 ≤ base k ^ 8 * max (R i) (R j) ^ 7 by positivity)).trans_eq
      (by unfold D; ring)

theorem fade_min {k i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    (15/16:ℝ)^k ≤ fade i j :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold gap; omega)

theorem base_fade (k : ℕ) : base k * (15/16:ℝ)^k = (15/8:ℝ)^k / 256 := by
  rw [base, R, div_mul_eq_mul_div, ← mul_pow]
  norm_num

theorem D_large {k i j : ℕ} (hk : 32 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    1000 * max (R i) (R j) ≤ D k i j := by
  have h : 1000 ≤ base k * fade i j := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (fade_min hi hj) (base_pos k).le)
    rw [base_fade]
    exact le_trans (b := (15/8:ℝ)^32 / 256) (by norm_num)
      (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by norm_num))
  rw [D, mul_right_comm]
  exact mul_le_mul_of_nonneg_right h ((R_pos i).le.trans (le_max_left _ _))

private theorem geometric (k : ℕ) :
    ∑ i ∈ Finset.range k, (15/16:ℝ)^i ≤ 16 := by
  rw [geom_sum_eq (by norm_num : (15/16:ℝ) ≠ 1)]
  rw [div_le_iff_of_neg (by norm_num : (15/16:ℝ)-1 < 0)]
  linarith [show 0 ≤ (15/16:ℝ)^k by positivity]

private theorem side_sum {k i : ℕ} (hi : i ≤ k) (S : Finset (Fin (k+1)))
    (hinj : Set.InjOn (fun j : Fin (k+1) => gap i j.val) S) :
    ∑ j ∈ S, fade i j ≤ 16 := by
  let f : Fin (k+1) → ℕ := fun j => gap i j
  have hsub : S.image f ⊆ Finset.range (k+1) := by
    intro t ht
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.mem_range]
    unfold f gap
    omega
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => (15/16:ℝ)^l)
    hsub (fun _ _ _ => by positivity)
  rw [Finset.sum_image hinj] at hh
  exact hh.trans (geometric _)

theorem fade_sum {k i : ℕ} (hi : i ≤ k) : ∑ j : Fin (k+1), fade i j ≤ 32 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (k+1) => j.val ≤ i)]
  refine le_trans (add_le_add (side_sum hi _ ?_) (side_sum hi _ ?_)) (by norm_num)
  all_goals
    intro x hx y hy he
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hy).2
    apply Fin.ext
    simp only [gap] at he
    omega

end WeightedHilbert.Rate.Placing
