import WeightedHilbert.CellSign
import WeightedHilbert.CellData

/-!
# From integer row bounds to a determinant sign

We use the same index for vectors and for cells, with the extra
coordinate numbered n. For an endpoint k/1000, the displacement
2k-(2s+1) from each midpoint in units of 1/2000 has absolute value
at least one. The same check therefore works at all endpoints.
-/
noncomputable section
namespace WeightedHilbert.Cells
open Matrix Finset
open Algebraic (cells)

abbrev Index (n : ℕ) := Fin n ⊕ Unit

variable {n : ℕ} {V : Seeds}

def idx : Index n → ℕ
  | .inl j => j.val
  | .inr _ => n

theorem idx_le (i : Index n) : idx i ≤ n := by
  cases i with
  | inl j => exact j.isLt.le
  | inr => exact le_rfl

theorem idx_inj : Function.Injective (@idx n) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (Fin.ext h)
  · exact (i.isLt.ne h).elim
  · exact (j.isLt.ne h.symm).elim
  · congr

lemma sum_idx {G : Type} [AddCommMonoid G] (f : ℕ → G) :
    ∑ i : Index n, f (idx i) = ∑ j ∈ Finset.range (n+1), f j := by
  rw [Fintype.sum_sum_type, Finset.sum_range_succ]
  simp only [idx, Fin.sum_univ_eq_sum_range, Fintype.sum_unique]

theorem hit (hn : n = 42 ∨ n = 43) {s : ℕ} (hs : s ∈ cells n) :
    ∃ i : Index n, cell n (idx i) = s := by
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hs
  have hj' : j ≤ n := by rw [Algebraic.cells_length hn] at hj; omega
  obtain ⟨i,hi⟩ : ∃ i : Index n, idx i = j := by
    rcases hj'.eq_or_lt with rfl | h
    · exact ⟨.inr (),rfl⟩
    · exact ⟨.inl ⟨j,h⟩,rfl⟩
  refine ⟨i,?_⟩
  rw [hi,cell,getElem!_pos (cells n) _ hj]

theorem cell_inj (hn : n = 42 ∨ n = 43) :
    Function.Injective (fun i : Index n => cell n (idx i)) := by
  intro i j he
  have h (k : Index n) : idx k < (cells n).length := by
    rw [Algebraic.cells_length hn]
    exact Nat.lt_succ_of_le (idx_le k)
  simp only [cell,getElem!_pos (cells n) (idx i) (h i),getElem!_pos (cells n) (idx j) (h j)] at he
  have inj := List.nodup_iff_injective_get.mp (Algebraic.cells_nodup hn)
  have he' : (⟨idx i,h i⟩ : Fin (cells n).length) = ⟨idx j,h j⟩ := inj he
  exact idx_inj (congrArg Fin.val he')

def c (n : ℕ) (V : Seeds) (i j : Index n) : ℝ := (C n V (idx i) (idx j)).1
def t (n : ℕ) (V : Seeds) (i j : Index n) : ℝ := (T n V (idx i) (idx j)).1
def w (n : ℕ) (V : Seeds) (i j : Index n) : ℝ := (S n V (idx i) (idx j)).1

def matrix (n : ℕ) (V : Seeds) (k : ℕ) (y : ℝ) : Matrix (Index n) (Index n) ℝ :=
  .of fun i j => c n V i j + (2*k:ℝ)*t n V i j + y*w n V i j

def displ (k : ℕ) (i : Index n) : ℝ := 2*(k:ℝ) - (mid n (idx i) : ℝ)
def mainDiag (n : ℕ) (V : Seeds) (k : ℕ) (i : Index n) : ℝ :=
  displ k i * t n V i i

def OK (n : ℕ) (V : Seeds) : Prop := ∀ i ≤ n, check n V i = true

lemma row (h : OK n V) (i : Index n) :
    ∑ j : Index n, (error n V (idx i) (idx j) : ℝ) < |t n V i i| := by
  have hh := h _ (idx_le i)
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at hh
  have he := hh.2
  have hs (f : ℕ → ℤ) (m : ℕ) : sumZ f m = ∑ j ∈ range m, f j := by
    induction m with
    | zero => rw [Finset.range_zero,sum_empty]; rfl
    | succ m ih =>
      change sumZ f m + f m = _
      rw [ih,sum_range_succ]
  rw [hs,← sum_idx, Int.natCast_natAbs] at he
  unfold t
  exact_mod_cast he

lemma real_part (h : OK n V) (i j : Index n) :
    (C n V (idx i) (idx j)).2 = 0 ∧ (T n V (idx i) (idx j)).2 = 0 ∧
      (S n V (idx i) (idx j)).2 = 0 := by
  have hh := h _ (idx_le i)
  rw [check,Bool.and_eq_true,List.all_eq_true] at hh
  have he := hh.1 _ (List.mem_range.mpr (Nat.lt_succ_of_le (idx_le j)))
  exact decide_eq_true_iff.mp he

lemma distance_one (k : ℕ) (i : Index n) : 1 ≤ |displ k i| := by
  unfold displ mid
  rw [le_abs]
  by_cases h : k ≤ cell n (idx i)
  · right
    have hi : (k:ℝ) ≤ cell n (idx i) := by exact_mod_cast h
    push_cast
    linarith
  · left
    have hi : (cell n (idx i):ℝ)+1 ≤ k := by exact_mod_cast (Nat.lt_of_not_le h)
    push_cast
    linarith

lemma element_bound (k : ℕ) {y : ℝ} (hy : |y| ≤ 1) (i j : Index n) :
    |matrix n V k y i j - diagonal (mainDiag n V k) i j| ≤
      |displ k i| * (error n V (idx i) (idx j) : ℝ) := by
  let z := c n V i j + (mid n (idx i):ℝ) * t n V i j
  let r := if i = j then (0:ℝ) else t n V i j
  have he : (error n V (idx i) (idx j) : ℝ) = |z| + |w n V i j| + |r| := by
    dsimp only [z,c,t,w,r,error]
    by_cases h : i = j
    · subst j; simp
    · simp [h,idx_inj.ne h]
  have ha : matrix n V k y i j - diagonal (mainDiag n V k) i j =
      z + y*w n V i j + displ k i*r := by
    simp only [matrix,of_apply,diagonal_apply,mainDiag,r,z,displ]
    split
    · subst j; ring
    · ring
  rw [he,ha]
  have hf : |z+y*w n V i j| ≤ |z|+|w n V i j| := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hy)
  apply (abs_add_le _ _).trans
  rw [abs_mul,mul_add]
  exact add_le_add (hf.trans (le_mul_of_one_le_left (by positivity) (distance_one _ _))) le_rfl

theorem signed (h : OK n V) (k : ℕ) {y : ℝ} (hy : |y| ≤ 1) :
    0 < (matrix n V k y).det * ∏ i, mainDiag n V k i := by
  apply det_sign
  intro i
  refine (sum_le_sum fun j _ => element_bound k hy i j).trans_lt ?_
  rw [← Finset.mul_sum,mainDiag,abs_mul]
  exact mul_lt_mul_of_pos_left (row h i) (lt_of_lt_of_le zero_lt_one (distance_one _ _))

end WeightedHilbert.Cells
