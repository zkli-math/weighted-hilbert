import WeightedHilbert.RatePlaceGreedy
import WeightedHilbert.RatePlaceShell

/-!
# Per-level estimates for the two row sums

The gain in the fourth-power estimate is the same geometric factor
that was used to place the levels. The first-power bound may be
coarser, since only its convergence to zero is used.
-/
noncomputable section
namespace WeightedHilbert.Rate.Placing

private theorem fade_product (i j : ℕ) {p : ℕ} (hp : p ≤ 8) :
    R i * R j ≤ max (R i) (R j) ^ 2 * fade i j ^ p := by
  have hM : 0 < max (R i) (R j) := (R_pos i).trans_le (le_max_left _ _)
  have hm := (fade_lower i j).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (fade_pos i j).le (fade_le_one i j) hp) hM.le)
  rw [← max_mul_min (R i) (R j), sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left hm hM.le

theorem fourth_level (k i j : ℕ) :
    R i * (R j)^3 * (2/D k i j ^ 4 + 8/(base k * R j * D k i j ^ 3)) ≤
      10 / base k ^ 4 * fade i j := by
  let M := max (R i) (R j)
  have hM : 0 < M := (R_pos i).trans_le (le_max_left _ _)
  have hb := base_pos k
  have hq := fade_pos i j
  have hj := R_pos j
  have hle : R j ≤ M := le_max_right _ _
  have h1 : R i * R j ^ 3 ≤ M ^ 4 * fade i j ^ 5 := by
    have h := mul_le_mul (fade_product i j (p := 5) (by decide)) (pow_le_pow_left₀ hj.le hle 2)
      (sq_nonneg _) (by positivity)
    unfold M at *
    convert h using 1 <;> ring
  have h2 : R i * R j ^ 2 ≤ M ^ 3 * fade i j ^ 4 := by
    have h := mul_le_mul (fade_product i j (p := 4) (by decide)) hle hj.le (by positivity)
    unfold M at *
    convert h using 1 <;> ring
  have e1 : R i * R j ^ 3 * (2/D k i j ^ 4) ≤ 2 / base k ^ 4 * fade i j := by
    change _ * (2/(base k * M * fade i j) ^ 4) ≤ _
    field_simp
    linarith only [h1]
  have e2 : R i * R j ^ 3 * (8/(base k * R j * D k i j ^ 3)) ≤
      8 / base k ^ 4 * fade i j := by
    change _ * (8/(base k * R j * (base k * M * fade i j) ^ 3)) ≤ _
    field_simp
    linarith only [h2]
  rw [mul_add]
  exact (add_le_add e1 e2).trans_eq (by ring)

theorem first_level {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    R j * (2 / D k i j + 4 * ((9*k:ℕ):ℝ) / (base k * R j)) ≤
      10000 * (k:ℝ) / (15/8:ℝ)^k := by
  have hb := base_pos k
  have hs := R_pos j
  have hw : 0 < (15/16:ℝ)^k := by positivity
  have hw' : (15/16:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hd : R j * (base k * (15/16:ℝ)^k) ≤ D k i j := by
    rw [mul_left_comm, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le)
      (fade_min hi hj) hw.le (by positivity)
  have h1 : R j * (2 / D k i j) ≤ 2 / (base k * (15/16:ℝ)^k) := by
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
      (show 0 ≤ (2:ℝ) by norm_num) (by positivity) hd) hs.le).trans_eq ?_
    field_simp
  have h2 : R j * (4 * ((9*k:ℕ):ℝ) / (base k * R j)) ≤
      36 * (k:ℝ) / (base k * (15/16:ℝ)^k) := by
    have h : base k * (15/16:ℝ)^k ≤ base k := mul_le_of_le_one_right hb.le hw'
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) (by positivity) h)
    push_cast
    exact le_of_eq (by field_simp; ring)
  rw [mul_add]
  refine (add_le_add h1 h2).trans ?_
  rw [base_fade]
  have hkr : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  field_simp
  linarith

end WeightedHilbert.Rate.Placing
