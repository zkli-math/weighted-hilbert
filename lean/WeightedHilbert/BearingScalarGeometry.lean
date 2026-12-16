import WeightedHilbert.BearingScalarRows

/-!
# Geometry in units of the row spacing

The left coordinate is compared with the grid, and the right
coordinate with the reversed grid. Distances between sites and
distances to either endpoint are bounded below by one in these units.
-/
noncomputable section
namespace WeightedHilbert.Bearing.Scalar

variable {k : ℕ} {A : Row k}

def fromLeft (A : Row k) (i : Fin k) := (A.x i - A.left) / A.h
def fromRight (A : Row k) (i : Fin k) := (A.right - A.x i) / A.h
def span (A : Row k) := (A.right - A.left) / A.h

theorem grid_ge (i : Fin k) : 1 ≤ grid k i := by
  unfold grid
  linarith [Nat.cast_nonneg (α := ℝ) i.val]

theorem grid_gap {i j : Fin k} (h : i < j) : 1 ≤ grid k j - grid k i := by
  have hi : i.val + 1 ≤ j.val := h
  have h' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hi
  unfold grid
  linarith

theorem grid_reverse (i : Fin k) : grid k i.rev = (k:ℝ)+1-grid k i := by
  rw [grid,grid,Fin.val_rev,Nat.cast_sub (show i.val+1 ≤ k from i.isLt)]
  push_cast
  ring

theorem grid_end (i : Fin k) :
    endWeight k i = 1/grid k i + 1/grid k i.rev := by
  rw [grid_reverse,endWeight,grid]
  ring

theorem left_ge (h : Sound A) (i : Fin k) : 1 ≤ fromLeft A i := by
  rw [fromLeft,le_div_iff₀ h.hp]
  linarith [h.lo i]

theorem right_ge (h : Sound A) (i : Fin k) : 1 ≤ fromRight A i := by
  rw [fromRight,le_div_iff₀ h.hp]
  linarith [h.hi i]

theorem span_eq (A : Row k) (i : Fin k) : span A = fromLeft A i + fromRight A i := by
  unfold span fromLeft fromRight
  ring

theorem span_ge (h : Sound A) : 2 ≤ span A := by
  let i : Fin k := ⟨0, by have := h.active; omega⟩
  rw [span_eq A i]
  linarith [left_ge h i,right_ge h i]

theorem scaled_gap (h : Sound A) {i j : Fin k} (hij : i < j) :
    1 ≤ (A.x j - A.x i) / A.h := by
  rw [le_div_iff₀ h.hp,one_mul]
  exact h.sep i j hij

theorem left_close (h : Sound A) (i : Fin k) :
    |fromLeft A i - grid k i| ≤ 100000 * A.err := by
  have he : fromLeft A i - grid k i =
      (A.x i - (A.left + A.h * grid k i)) / A.h := by
    unfold fromLeft
    have hh := h.hp
    field_simp
    ring
  rw [he,abs_div,abs_of_pos h.hp,div_le_iff₀ h.hp]
  exact h.grid i

theorem span_close (h : Sound A) :
    |span A - ((k:ℝ)+1)| ≤ 100000 * A.err := by
  have he : span A - ((k:ℝ)+1) =
      (A.right - A.left - A.h*((k:ℝ)+1)) / A.h := by
    unfold span
    have hh := h.hp
    field_simp
  rw [he,abs_div,abs_of_pos h.hp,div_le_iff₀ h.hp]
  exact h.extent

theorem right_close (h : Sound A) (i : Fin k) :
    |fromRight A i - grid k i.rev| ≤ 200000 * A.err := by
  rw [grid_reverse]
  have h0 := span_close h
  rw [span_eq A i] at h0
  have h1 := abs_le.mp (left_close h i)
  have h2 := abs_le.mp h0
  rw [abs_le]
  constructor <;> linarith

theorem gap_close (h : Sound A) (i j : Fin k) :
    |(A.x j - A.x i)/A.h - (grid k j - grid k i)| ≤ 200000 * A.err := by
  have he : (A.x j - A.x i)/A.h - (grid k j - grid k i) =
      (fromLeft A j - grid k j) - (fromLeft A i - grid k i) := by
    unfold fromLeft
    ring
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add (left_close h j) (left_close h i)).trans_eq (by ring))

lemma reciprocal {x y d : ℝ} (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ y) :
    |1/x-1/y| ≤ |x-y| / d^2 := by
  have hx' := hd.trans_le hx
  have hy' := hd.trans_le hy
  rw [show 1/x-1/y = (y-x)/(x*y) by field_simp, abs_div, abs_sub_comm y x,
    abs_of_pos (mul_pos hx' hy')]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hd _)
    (by rw [sq]; exact mul_le_mul hx hy hd.le hx'.le)

theorem inside_close (h : Sound A) (i : Fin k) :
    |A.h * A.inside (A.x i) - endWeight k i| ≤ 300000 * A.err := by
  have he : A.h * A.inside (A.x i) = 1/fromLeft A i + 1/fromRight A i := by
    rw [Row.inside,fromLeft,fromRight,mul_add,mul_one_div,mul_one_div,one_div_div,one_div_div]
  rw [he,grid_end,add_sub_add_comm]
  have h1 := reciprocal zero_lt_one (left_ge h i) (grid_ge i)
  have h2 := reciprocal zero_lt_one (right_ge h i) (grid_ge i.rev)
  simp only [one_pow,div_one] at h1 h2
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add (h1.trans (left_close h i)) (h2.trans (right_close h i))).trans_eq (by ring)

end WeightedHilbert.Bearing.Scalar
