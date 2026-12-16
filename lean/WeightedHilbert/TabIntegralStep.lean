import WeightedHilbert.TabIntegralChord

/-! Directed rounding of mass, reciprocal differences and both average kernels. -/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Tab.IntCheck

variable {l r h n d : ℕ}

lemma ceilDiv_ge (n : ℕ) (hd : 0 < d) : n ≤ ceilDiv n d * d := by
  have h := Nat.lt_div_mul_add (a := n+d-1) hd
  unfold ceilDiv
  omega

lemma ceilDiv_bound (n : ℕ) (hd : 0 < d) :
    (n:ℝ)/d ≤ (ceilDiv n d:ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast ceilDiv_ge n hd

lemma point_mul (a b c d : ℕ) : point a b * point c d = point (a*c) (b*d) := by
  simp only [point, Nat.cast_mul, div_mul_div_comm]

lemma point_add (a b d : ℕ) : point a d + point b d = point (a+b) d := by
  simp only [point, Nat.cast_add, add_div]

lemma point_zero (d : ℕ) : point 0 d = 0 := by simp [point]

lemma point_ceil {w : ℝ} (n : ℕ) {m d : ℕ} (hd : 0 < d) (hm : 0 < m)
    (he : w * d = (n:ℝ)/m) : w ≤ point (ceilDiv n m) d :=
  (le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr (he.trans_le (ceilDiv_bound _ hm))

lemma weight_bound (hl : 0 < l) (hlr : l < r) :
    1/edge l - 1/edge r ≤ point (ceilDiv (N*V*(r-l)) (l*r)) N := by
  have hr := hl.trans hlr
  have hv := V_pos
  apply point_ceil _ N_pos (by positivity)
  unfold edge point
  rw [Nat.cast_mul, Nat.cast_sub hlr.le]
  push_cast
  field_simp

lemma mass_bound (h : ℕ) (hlr : l < r) :
    height h * (edge r - edge l) ≤ point (mass l r h) H := by
  apply point_ceil _ H_pos (by decide)
  unfold height edge point H N V
  rw [Nat.cast_mul, Nat.cast_sub hlr.le]
  push_cast
  ring

lemma kp_bound (hd : 0 < d) (hlr : l < r) :
    Warmup.whole (edge l) (edge r) (point n d) ≤
      (edge r - edge l) * point (kpStep n d l r) B := by
  have hv := V_pos
  have hh : 1 / ((1+point n d*edge l)*(1+point n d*edge r)) ≤
      point (kpStep n d l r) B := by
    apply point_ceil _ B_pos (by positivity)
    unfold edge point
    push_cast
    field_simp
  rw [Warmup.whole, ← mul_one_div]
  exact mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr (edge_lt hlr).le)

private lemma pos_diff (hd : 0 < d) (h : 2*n*l ≤ d*V) : n*l < d*V := by
  have hp := Nat.mul_pos hd V_pos
  rw [mul_assoc] at h
  omega

lemma km_bound (hd : 0 < d) (hlr : l < r) :
    Warmup.backwardStep (edge l) (edge r) (point n d) ≤
      (edge r - edge l) * point (kmStep n d l r) B := by
  have hv := V_pos
  unfold Warmup.backwardStep kmStep
  simp only [cut_iff hd]
  split_ifs with hr hl
  · have hl := (Nat.mul_le_mul_left (2*n) hlr.le).trans hr
    have hl' := pos_diff hd hl
    have hr' := pos_diff hd hr
    have h₁ : 0 < (d:ℝ)*V - n*l := sub_pos_of_lt (by exact_mod_cast hl')
    have h₂ : 0 < (d:ℝ)*V - n*r := sub_pos_of_lt (by exact_mod_cast hr')
    have hh : 1 / ((1+(-point n d)*edge l)*(1+(-point n d)*edge r)) ≤
        point (ceilDiv (B*(d*V)^2) ((d*V-n*l)*(d*V-n*r))) B := by
      apply point_ceil _ B_pos (Nat.mul_pos (Nat.sub_pos_of_lt hl') (Nat.sub_pos_of_lt hr'))
      unfold edge point
      rw [Nat.cast_mul _ (_:ℕ), Nat.cast_mul, Nat.cast_sub hl'.le, Nat.cast_sub hr'.le]
      push_cast
      have h₃ : 0 < 1 + -((n:ℝ)/d) * ((l:ℝ)/V) := by field_simp; linarith
      have h₄ : 0 < 1 + -((n:ℝ)/d) * ((r:ℝ)/V) := by field_simp; linarith
      rw [neg_mul, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg]
      field_simp
    rw [Warmup.whole, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr (edge_lt hlr).le)
  · have hl' := pos_diff hd hl
    have hn : 0 < n := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn] at hr
      simp at hr
    rw [← div_le_iff₀' (sub_pos.mpr (edge_lt hlr))]
    apply point_ceil _ B_pos
      (Nat.mul_pos (Nat.mul_pos hn (Nat.sub_pos_of_lt hl')) (Nat.sub_pos_of_lt hlr))
    unfold Warmup.partialStep edge point
    simp only [Nat.cast_mul, Nat.cast_sub hl, Nat.cast_sub hlr.le, Nat.cast_sub hl'.le]
    push_cast
    have h₁ : 0 < (d:ℝ)*V - n*l := sub_pos_of_lt (by exact_mod_cast hl')
    have h₂ : 0 < 1 - (n:ℝ)/d * ((l:ℝ)/V) := by field_simp; linarith
    have h₃ : 0 < (r:ℝ) - l := sub_pos_of_lt (by exact_mod_cast hlr)
    have h₄ : 0 < (r:ℝ)/V - (l:ℝ)/V := sub_pos.mpr (edge_lt hlr)
    field_simp
    ring
  · simp [point]

lemma bound_product {q : ℝ} {k : ℕ} (h : ℕ) (hlr : l < r)
    (hb : q ≤ (edge r - edge l) * point k B) :
    height h * q ≤ point (mass l r h*k) (H*B) := by
  rw [← point_mul]
  apply (mul_le_mul_of_nonneg_left hb (point_nonneg h N)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mass_bound h hlr) (point_nonneg _ _)

end WeightedHilbert.Tab.IntCheck
