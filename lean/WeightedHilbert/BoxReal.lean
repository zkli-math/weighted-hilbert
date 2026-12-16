import Arithmetic.Box
import WeightedHilbert.Basic

/-!
# Outward rounding

All the rounding estimates reduce to the integer inequality (m / n) n ≤ m
for n positive. No floating-point operation occurs.
-/
noncomputable section

namespace WeightedHilbert.Box

def val (a : ℤ) : ℝ := a / (S : ℝ)
def Contains (a : Box) (x : ℝ) : Prop := val a.lo ≤ x ∧ x ≤ val a.hi

theorem S_pos : 0 < S := by norm_num [S]
theorem real_S_pos : 0 < (S : ℝ) := Int.cast_pos.mpr S_pos

theorem val_mono : StrictMono val := by
  intro a b h
  exact div_lt_div_of_pos_right (Int.cast_lt.mpr h) real_S_pos

@[simp] theorem val_zero : val 0 = 0 := by simp [val]
@[simp] theorem val_S : val S = 1 := div_self real_S_pos.ne'
@[simp] theorem val_add (a b : ℤ) : val (a+b) = val a + val b := by
  simp [val, add_div]
@[simp] theorem val_neg (a : ℤ) : val (-a) = -val a := by
  simp [val, neg_div]
@[simp] theorem val_sub (a b : ℤ) : val (a-b) = val a - val b := by
  simp [val, sub_div]
@[simp] theorem val_min (a b : ℤ) : val (min a b) = min (val a) (val b) :=
  val_mono.monotone.map_min
@[simp] theorem val_max (a b : ℤ) : val (max a b) = max (val a) (val b) :=
  val_mono.monotone.map_max
@[simp] theorem val_le_val {a b : ℤ} : val a ≤ val b ↔ a ≤ b := val_mono.le_iff_le
@[simp] theorem val_lt_val {a b : ℤ} : val a < val b ↔ a < b := val_mono.lt_iff_lt

@[simp] theorem val_pos {a : ℤ} : 0 < val a ↔ 0 < a := by
  simpa only [val_zero] using (val_lt_val (a := 0) (b := a))
@[simp] theorem val_nonneg {a : ℤ} : 0 ≤ val a ↔ 0 ≤ a := by
  simpa only [val_zero] using (val_le_val (a := 0) (b := a))
@[simp] theorem val_lt_zero {a : ℤ} : val a < 0 ↔ a < 0 := by
  simpa only [val_zero] using (val_lt_val (a := a) (b := 0))

variable {X Y : Box} {x y : ℝ}

theorem Contains.ordered (hx : X.Contains x) : X.lo ≤ X.hi :=
  val_le_val.mp (hx.1.trans hx.2)
theorem Contains.pos (hx : X.Contains x) (h : 0 < X.lo) : 0 < x :=
  (val_pos.mpr h).trans_le hx.1
theorem Contains.nonneg (hx : X.Contains x) (h : 0 ≤ X.lo) : 0 ≤ x :=
  (val_nonneg.mpr h).trans hx.1
theorem Contains.neg_of_hi (hx : X.Contains x) (h : X.hi < 0) : x < 0 :=
  hx.2.trans_lt (val_lt_zero.mpr h)
theorem Contains.ne (hx : X.Contains x) (h : X.hi < 0 ∨ 0 < X.lo) : x ≠ 0 := by
  rcases h with h|h
  · exact (hx.neg_of_hi h).ne
  · exact (hx.pos h).ne'

theorem Contains.weaken (hx : X.Contains x) (hl : Y.lo ≤ X.lo) (hr : X.hi ≤ Y.hi) :
    Y.Contains x :=
  ⟨(val_mono.monotone hl).trans hx.1,hx.2.trans (val_mono.monotone hr)⟩

theorem Contains.hull_left (hx : X.Contains x) (Y : Box) : (X.hull Y).Contains x :=
  hx.weaken (min_le_left _ _) (le_max_left _ _)
theorem Contains.hull_right (hy : Y.Contains y) (X : Box) : (X.hull Y).Contains y :=
  hy.weaken (min_le_right _ _) (le_max_right _ _)
theorem Contains.err (hx : X.Contains x) : X.err.Contains x :=
  hx.weaken (neg_le.mpr (le_max_left _ _)) (le_max_right _ _)
theorem Contains.err_of_abs (hx : X.Contains x) (h : |y| ≤ |x|) : X.err.Contains y := by
  have ha := abs_le.mpr (show -val X.err.hi ≤ x ∧ x ≤ val X.err.hi from
    ⟨by simpa [Box.err] using hx.err.1,hx.err.2⟩)
  have ht := abs_le.mp (h.trans ha)
  exact ⟨by simpa [Box.err] using ht.1,ht.2⟩

theorem contains_point (a : ℤ) : (point a).Contains (val a) := ⟨le_rfl,le_rfl⟩
theorem contains_int (a : ℤ) : (ofInt a).Contains (a : ℝ) := by
  have h : val (a*S) = (a : ℝ) := by
    rw [val,Int.cast_mul,mul_div_cancel_right₀ _ real_S_pos.ne']
  exact h ▸ contains_point (a*S)

theorem contains_nat (a : ℕ) : (a : Box).Contains (a : ℝ) := by
  simpa only [Int.cast_natCast] using contains_int (a : ℤ)
theorem contains_zero : (0 : Box).Contains 0 := by
  change (ofInt 0).Contains 0
  simpa only [Int.cast_zero] using contains_int 0
theorem contains_one : (1 : Box).Contains 1 := by
  change (ofInt 1).Contains 1
  simpa only [Int.cast_one] using contains_int 1

theorem floor_le (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ)/b := by
  apply (le_div_iff₀ (Int.cast_pos.mpr hb)).2
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem down_le (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    (down a b : ℝ) ≤ (a : ℝ)/b := by
  rcases lt_or_gt_of_ne hb with h|h
  · rw [down,if_pos h]
    simpa only [Int.cast_neg,neg_div_neg_eq] using floor_le (-a) (neg_pos.mpr h)
  · rw [down,if_neg h.not_gt]
    exact floor_le _ h

theorem val_floor (a : ℤ) {b : ℤ} (hb : 0 < b) :
    val (a/b) ≤ val a / (b : ℝ) := by
  rw [val,val,div_right_comm (a : ℝ)]
  exact div_le_div_of_nonneg_right (floor_le _ hb) real_S_pos.le

theorem val_ceil (a : ℤ) {b : ℤ} (hb : 0 < b) :
    val a / (b : ℝ) ≤ val (-(-a/b)) := by
  rw [val_neg,le_neg]
  simpa only [val_neg, neg_div] using val_floor (-a) hb

theorem contains_rat (a b : ℤ) (hb : 0 < b) : (rat a b).Contains ((a : ℝ)/b) := by
  have h : val (a*S) = (a : ℝ) := by
    rw [val,Int.cast_mul,mul_div_cancel_right₀ _ real_S_pos.ne']
  exact ⟨(val_floor _ hb).trans_eq (congrArg (· / (b:ℝ)) h),
    (congrArg (· / (b:ℝ)) h.symm).trans_le (val_ceil _ hb)⟩

theorem Contains.add (hx : X.Contains x) (hy : Y.Contains y) : (X+Y).Contains (x+y) := by
  change val (X.lo+Y.lo) ≤ x+y ∧ x+y ≤ val (X.hi+Y.hi)
  rw [val_add,val_add]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem Contains.neg (hx : X.Contains x) : (-X).Contains (-x) := by
  change val (-X.hi) ≤ -x ∧ -x ≤ val (-X.lo)
  rw [val_neg,val_neg]
  exact ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

theorem Contains.sub (hx : X.Contains x) (hy : Y.Contains y) : (X-Y).Contains (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg


private theorem val_mul (a b : ℤ) : val (a*b) / S = val a * val b := by
  rw [val,Int.cast_mul,val,val]
  ring

private theorem lower_prod {a b c d u v : ℝ}
    (hu : a ≤ u ∧ u ≤ b) (hv : c ≤ v ∧ v ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ u*v := by
  have hl (p : ℝ) : min (p*c) (p*d) ≤ p*v := by
    rcases le_total 0 p with h|h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hv.1 h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hv.2 h)
  rcases le_total 0 v with h|h
  · exact (min_le_left _ _).trans ((hl a).trans (mul_le_mul_of_nonneg_right hu.1 h))
  · exact (min_le_right _ _).trans ((hl b).trans (mul_le_mul_of_nonpos_right hu.2 h))

private theorem upper_prod {a b c d u v : ℝ}
    (hu : a ≤ u ∧ u ≤ b) (hv : c ≤ v ∧ v ≤ d) :
    u*v ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have hr (p : ℝ) : p*v ≤ max (p*c) (p*d) := by
    rcases le_total 0 p with h|h
    · exact (mul_le_mul_of_nonneg_left hv.2 h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hv.1 h).trans (le_max_left _ _)
  rcases le_total 0 v with h|h
  · exact ((mul_le_mul_of_nonneg_right hu.2 h).trans (hr b)).trans (le_max_right _ _)
  · exact ((mul_le_mul_of_nonpos_right hu.1 h).trans (hr a)).trans (le_max_left _ _)

theorem Contains.mul (hx : X.Contains x) (hy : Y.Contains y) :
    (X*Y).Contains (x*y) := by
  change (Box.mul X Y).Contains (x*y)
  unfold Box.mul Contains
  dsimp only
  constructor
  · apply (val_floor _ S_pos).trans
    simp only [val_min, ← min_div_div_right real_S_pos.le, val_mul]
    exact lower_prod hx hy
  · apply le_trans _ (val_ceil _ S_pos)
    simp only [val_max, ← max_div_div_right real_S_pos.le, val_mul]
    exact upper_prod hx hy

theorem Contains.pmul (hx : X.Contains x) (hy : Y.Contains y)
    (hX : 0 ≤ X.lo) (hY : 0 ≤ Y.lo) : (X.pmul Y).Contains (x*y) := by
  constructor
  · apply (val_floor _ S_pos).trans
    rw [val_mul]
    exact mul_le_mul hx.1 hy.1 (val_nonneg.mpr hY) (hx.nonneg hX)
  · apply le_trans _ (val_ceil _ S_pos)
    rw [val_mul]
    exact mul_le_mul hx.2 hy.2 (hy.nonneg hY) ((hx.nonneg hX).trans hx.2)

theorem Contains.pow (hx : X.Contains x) (n : ℕ) : (X^n).Contains (x^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact contains_one
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hx

theorem inv_lower {a : ℤ} (ha : a ≠ 0) :
    val (down (S*S) a) ≤ (val a)⁻¹ := by
  rw [val,val]
  apply (div_le_div_of_nonneg_right (down_le _ ha) real_S_pos.le).trans_eq
  rw [Int.cast_mul, inv_div]
  have := real_S_pos.ne'
  field_simp

theorem inv_upper {a : ℤ} (ha : a ≠ 0) :
    (val a)⁻¹ ≤ val (-down (-(S*S)) a) := by
  rw [val_neg,le_neg,val,val]
  apply (div_le_div_of_nonneg_right (down_le _ ha) real_S_pos.le).trans_eq
  rw [Int.cast_neg,Int.cast_mul, inv_div]
  have := real_S_pos.ne'
  field_simp

theorem Contains.inv (hx : X.Contains x) (hne : X.hi < 0 ∨ 0 < X.lo) :
    (X⁻¹).Contains x⁻¹ := by
  rcases hne with h|h
  · have hl := hx.ordered.trans_lt h
    constructor
    · apply (inv_lower h.ne).trans
      rw [← one_div, ← one_div x]
      exact one_div_le_one_div_of_neg_of_le (val_lt_zero.mpr h) hx.2
    · apply le_trans _ (inv_upper hl.ne)
      rw [← one_div, ← one_div (val X.lo)]
      exact one_div_le_one_div_of_neg_of_le (hx.neg_of_hi h) hx.1
  · have hr := h.trans_le hx.ordered
    exact ⟨(inv_lower hr.ne').trans (inv_anti₀ (hx.pos h) hx.2),
      (inv_anti₀ (val_pos.mpr h) hx.1).trans (inv_upper h.ne')⟩

theorem Contains.div (hx : X.Contains x) (hy : Y.Contains y) (hne : Y.hi < 0 ∨ 0 < Y.lo) :
    (X/Y).Contains (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul (hy.inv hne)

end WeightedHilbert.Box

