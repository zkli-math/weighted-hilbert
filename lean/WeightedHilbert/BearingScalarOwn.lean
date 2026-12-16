import WeightedHilbert.BearingScalarGeometry

/-!
# The scalar price at a site of the row

The stopping term is unchanged in normalized coordinates, and
the passing term at each other site changes by a bounded multiple
of the row distortion.
-/
noncomputable section
namespace WeightedHilbert.Bearing.Scalar

variable {k : ℕ} {a μ : ℝ} {A : Row k}

lemma sum_bound (hk : k = 42 ∨ k = 43) {f : Fin k → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, |f i| ≤ b) : |∑ i, f i| ≤ 43*b := by
  have hkr : (k:ℝ) ≤ 43 := by exact_mod_cast (show k ≤ 43 by omega)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hkr hb

lemma sum_change (hk : k = 42 ∨ k = 43) {f g : Fin k → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, |f i-g i| ≤ b) : |(∑ i, f i) - (∑ i, g i)| ≤ 43*b := by
  rw [← Finset.sum_sub_distrib]
  exact sum_bound hk hb h

private lemma pair_bound (hc : Crossing a μ) (h : Sound A) (i j : Fin k) :
    |signedPay a j ((A.x j - A.x i)/A.h) - signedPay a j (grid k j - grid k i)| ≤
      12856 * (200000*A.err) := by
  have hk := h.active
  rcases lt_trichotomy i j with hlt|he|hgt
  · have h1 := scaled_gap h hlt
    have h2 := grid_gap hlt
    rw [signedPay,signedPay,if_pos (zero_lt_one.trans_le h1),if_pos (zero_lt_one.trans_le h2)]
    have hh := unitPay_shift hc hk j le_rfl h1 h2
    simp only [one_pow,div_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (gap_close h i j) (by norm_num))
  · subst j
    simp only [sub_self,zero_div,abs_zero]
    have := h.nn
    positivity
  · have h1 := scaled_gap h hgt
    have h2 := grid_gap hgt
    have hx : (A.x j - A.x i)/A.h < 0 :=
      div_neg_of_neg_of_pos (by linarith [h.sep j i hgt,h.hp]) h.hp
    have hy : grid k j - grid k i < 0 := by linarith
    rw [signedPay,signedPay,if_neg hx.not_gt,if_pos hx,if_neg hy.not_gt,if_pos hy,
      ← neg_div,neg_sub,neg_sub]
    have hh := unitPay_shift hc hk j.rev le_rfl h1 h2
    simp only [one_pow,div_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (gap_close h j i) (by norm_num))

theorem own_bound (hc : Crossing a μ) (h : Sound A) (i : Fin k) :
    Paid (A.x i) (A.own a i) ∧
      |price (A.x i) (A.own a i) - (2*Real.pi*μ/A.h - D a * A.inside (A.x i))| ≤
        10^13 * A.err / A.h := by
  obtain ⟨hi,he⟩ := own_eq hc h.active h.hp i
  refine ⟨hi,?_⟩
  have hs := sum_change h.active (show 0 ≤ 12856 * (200000*A.err) by
    have := h.nn; positivity) (pair_bound hc h i)
  have hD := mul_le_mul (D_bound hc) (inside_close h i) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hD
  have ht := abs_le.mp hD
  have hh := abs_le.mp hs
  have hm := own_model hc h.active i
  have hp := h.hp
  rw [he, show 2*Real.pi*μ/A.h - D a * A.inside (A.x i) =
      (2*Real.pi*μ - D a * (A.h * A.inside (A.x i))) / A.h by field_simp,
    ← sub_div,abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [abs_le]
  constructor <;> linarith [h.nn]

end WeightedHilbert.Bearing.Scalar
