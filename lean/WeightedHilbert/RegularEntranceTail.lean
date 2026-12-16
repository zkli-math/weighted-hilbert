import WeightedHilbert.RegularProfilesBasic

/-!
# Bounds for the regular exponents

The alternative calculation in secondary/README.md. Every term retained in the denominator is at least as
far from the observation point as the current site. This yields a
common leading term on the two reflected rays.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.RegularEntrance
open Regular

variable {n : ℕ} {m : Fin n → ℝ}

lemma mass_sum_pos (hm : ∀ i, 0 < m i) (i : Fin n) : 0 < ∑ j, m j :=
  (hm i).trans_le (Finset.single_le_sum (fun j _ => (hm j).le) (Finset.mem_univ i))

private lemma later_bound (hm : ∀ i, 0 < m i) (i : Fin n) {v : ℝ} (hv : 0 < v) :
    later Finset.univ (fun j => |grid n i + v - grid n j|)
      (fun j => pole (grid n) m j (grid n i + v)) i + m i / v^2 ≤
      (∑ j, m j) / v^2 := by
  unfold later
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ m (Finset.mem_univ i), if_neg (lt_irrefl _),
    add_zero, add_div, Finset.sum_div]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j _
  split_ifs with h
  · simp only [add_sub_cancel_left, abs_of_pos hv] at h
    have hh := pow_le_pow_left₀ hv.le h.le 2
    rw [sq_abs] at hh
    exact div_le_div_of_nonneg_left (hm j).le (by positivity) hh
  · exact div_nonneg (hm j).le (sq_nonneg _)

private lemma log_bound {b m M v : ℝ} (hb : 0 ≤ b) (hm : 0 < m) (hM : 0 < M)
    (hv : 0 < v) (hle : b + m/v^2 ≤ M/v^2) :
    m/(v^2+M) ≤ Real.log (1 + m/v^2 / (1+b)) ∧
    Real.log (1 + m/v^2 / (1+b)) ≤ m/v^2 := by
  have hd : 0 < 1+b := by positivity
  have ht : 0 < 1 + m/v^2 / (1+b) := by positivity
  constructor
  · calc
      _ = (m/v^2) / (1 + M/v^2) := by field_simp
      _ ≤ (m/v^2) / (1 + (b + m/v^2)) := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = 1 - (1 + m/v^2/(1+b))⁻¹ := by
        rw [← add_assoc]
        field_simp
        ring
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos ht
  · have h := Real.log_le_sub_one_of_pos ht
    linarith only [h, div_le_self (show 0 ≤ m/v^2 by positivity) (show 1 ≤ 1+b by linarith)]

/-- The three simultaneous bounds in (C.1). -/
theorem tailK (hm : ∀ i, 0 < m i) (i : Fin n) {v : ℝ} (hv : 0 < v) :
    m i / v^2 - m i * (∑ j, m j) / v^4 ≤ m i / (v^2 + ∑ j, m j) ∧
    m i / (v^2 + ∑ j, m j) ≤ K m i v ∧ K m i v ≤ m i / v^2 := by
  have hM := mass_sum_pos hm i
  have hmi := hm i
  constructor
  · have h : 0 ≤ (∑ j, m j)^2 := sq_nonneg _
    field_simp
    linarith only [h]
  rw [K_at m i hv, passLog]
  simp only [pole, add_sub_cancel_left]
  exact log_bound (later_nonneg _ _ (fun j => div_nonneg (hm j).le (sq_nonneg _)) _)
    hmi hM hv (later_bound hm i hv)

end WeightedHilbert.RegularEntrance
