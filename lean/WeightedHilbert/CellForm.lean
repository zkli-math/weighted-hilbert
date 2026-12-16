import WeightedHilbert.CellBounds
import WeightedHilbert.PencilModel
import WeightedHilbert.BorderDegree

/-!
# The integer array before changing coordinates

Multiply the bordered array by the same positive integer H at every
endpoint. The two parameters can then be kept separate throughout.
-/
noncomputable section
namespace WeightedHilbert.Cells
open Matrix ComplexConjugate
open Pencil (GI embed multiple cast_divisor)
open Algebraic (border core entry bordered)
variable {n : ℕ}

def constant (n : ℕ) : Matrix (Index n) (Index n) ℂ :=
  .of fun i j => embed (base n (idx i) (idx j))
def slopes (n : ℕ) : Matrix (Index n) (Index n) ℂ :=
  diagonal (fun i => (slope n (idx i) : ℂ))
def weights (n : ℕ) : Matrix (Index n) (Index n) ℂ :=
  diagonal (fun i => (weight n (idx i) : ℂ))

def level (x : ℝ) : ℝ := 20000000*x-63162267

lemma in_band {x : ℝ} (hx : x ∈ Set.Icc (31581133/10000000) (31581134/10000000)) :
    |level x| ≤ 1 := by
  rw [abs_le,level]
  constructor <;> linarith only [hx.1,hx.2]

lemma embed_pair (r s : ℤ) : embed (r,s) = r + (s:ℂ)*Complex.I := by
  apply Complex.ext <;> simp [embed]

lemma div_cast (k : ℤ) (hk : -43 ≤ k) (hl : k ≤ 43) :
    ((multiple/k:ℤ):ℂ) = (multiple:ℂ) / (k:ℂ) := by
  simpa using congrArg Complex.ofReal (cast_divisor k hk hl)

lemma slope_left (hn : n ≤ 43) (j : Fin n) :
    (slope n j : ℂ) = -10000*(multiple:ℂ)*endWeight n j := by
  rw [slope, if_neg j.isLt.ne]
  push_cast
  rw [div_cast _ (by omega) (by omega), div_cast _ (by omega) (by omega)]
  unfold endWeight
  push_cast
  ring

lemma constant_left (hn : n ≤ 43) (i j : Fin n) :
    embed (base n i j) =
      (if i = j then 63162267*(multiple:ℂ) else 0) - (H:ℂ)*entry n i j := by
  rw [base,if_neg i.isLt.ne,if_neg j.isLt.ne,embed_pair,entry,grid,grid,
    add_sub_add_right_eq_sub, H]
  push_cast
  rw [div_cast _ (by omega) (by omega)]
  push_cast
  by_cases h : i = j
  · subst j; simp
  · simp only [if_neg h,if_neg (Fin.val_ne_of_ne h)]
    ring

theorem scaled_eq (hn : n ≤ 43) (k : ℕ) (x : ℝ) :
    constant n + (2*k:ℂ) • slopes n + ((level x):ℂ) • weights n =
      (H:ℂ) • border n (((k:ℝ)/1000):ℂ) (x:ℂ) := by
  apply Matrix.ext
  rintro (i|i) (j|j)
  · simp only [constant,slopes,weights,add_apply,smul_apply,smul_eq_mul,of_apply,
      diagonal_apply, idx,border,bordered,fromBlocks_apply₁₁,core,sub_apply,weight,
      if_neg i.isLt.ne,slope_left hn,constant_left hn,Sum.inl.injEq]
    unfold H level
    push_cast
    split <;> ring
  · simp [constant,slopes,weights,border,bordered,idx,base,i.isLt.ne,embed_pair]
  · simp [constant,slopes,weights,border,bordered,idx,base,j.isLt.ne,embed_pair]
  · cases i; cases j
    simp [constant,slopes,weights,border,bordered,idx,base,weight,slope,embed_pair,H]
    ring

end WeightedHilbert.Cells
