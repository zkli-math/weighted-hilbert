import WeightedHilbert.PencilBasic
import Arithmetic.PencilInteger

/-!
# One step of signed elimination

On clearing the positive pivot, the error in each component is a remainder
of integer division. Its absolute value is at most the pivot. This gives the
diagonal allowance used in the integer test.
-/
noncomputable section
open ComplexConjugate
namespace WeightedHilbert.Pencil

def embed (z : GI) : ℂ := ⟨z.1,z.2⟩

def Symm (n : ℕ) (a : Table) : Prop :=
  ∀ i j : Fin n, (a i j).1 = (a j i).1 ∧ (a i j).2 = -(a j i).2

theorem Symm.conj {n : ℕ} {a : Table} (h : Symm n a) (i j : Fin n) :
    embed (a i j) = conj (embed (a j i)) := by
  apply Complex.ext
  · change ((a i j).1 : ℝ) = ((a j i).1 : ℝ)
    rw [(h i j).1]
  · change ((a i j).2 : ℝ) = -((a j i).2 : ℝ)
    exact_mod_cast (h i j).2

theorem Symm.diagonal {n : ℕ} {a : Table} (h : Symm n a) (i : Fin n) :
    embed (a i i) = (((a i i).1 : ℝ) : ℂ) := by
  have hi := (h i i).2
  have hz : (a i i).2 = 0 := by omega
  apply Complex.ext
  · rfl
  · change ((a i i).2 : ℝ) = 0
    rw [hz, Int.cast_zero]

theorem Symm.reduce {k : ℕ} {a : Table} (h : Symm (k+1) a) (pos : Bool) :
    Symm k (reduceAt pos a k) := by
  intro i j
  have hsymm : (a i j).1 = (a j i).1 ∧ (a i j).2 = -(a j i).2 := h i.castSucc j.castSucc
  dsimp [reduceAt]
  constructor
  · rw [hsymm.1, mul_comm (a k i).1, mul_comm (a k i).2]
    by_cases he : i.val = j.val
    · simp only [if_pos he, if_pos he.symm]
    · simp only [if_neg he, if_neg (Ne.symm he)]
  · rw [hsymm.2, show (a k i).1 * (a k j).2 - (a k i).2 * (a k j).1 =
        -((a k j).1 * (a k i).2 - (a k j).2 * (a k i).1) by ring, Int.neg_tdiv]
    ring

def err (a : Table) (k i j : ℕ) : ℂ :=
  let p := (a k k).1
  let u := a k i
  let v := a k j
  embed ((u.1*v.1 + u.2*v.2).tmod p, (u.1*v.2 - u.2*v.1).tmod p)

theorem err_le (a : Table) (k i j : ℕ) (hp : 0 < (a k k).1) :
    ‖err a k i j‖ ≤ 2 * ((a k k).1 : ℝ) := by
  have aux (x : ℤ) : |((x.tmod (a k k).1 : ℤ) : ℝ)| ≤ ((a k k).1 : ℝ) := by
    rw [← Int.cast_abs, Int.cast_le, abs_le]
    exact ⟨neg_le.mp (by rw [← Int.neg_tmod]; exact (Int.tmod_lt_of_pos _ hp).le),
      (Int.tmod_lt_of_pos _ hp).le⟩
  apply le_trans (Complex.norm_le_abs_re_add_abs_im _)
  rw [two_mul]
  exact add_le_add (aux _) (aux _)

def shift (pos : Bool) (k : ℕ) : ℝ := if pos then -(2*k) else 2*k

theorem entry_identity (pos : Bool) (a : Table) (k i j : ℕ) :
    ((((a k k).1 : ℝ) : ℂ)) * embed (reduceAt pos a k i j) =
    (((a k k).1 : ℝ) : ℂ) * embed (a i j) - conj (embed (a k i)) * embed (a k j) +
      err a k i j + if i = j then (((a k k).1 : ℝ) : ℂ) * (shift pos k : ℂ) else 0 := by
  have hh : (((if i = j then if pos then -(2*(k:ℤ)) else 2*k else 0 : ℤ) : ℝ)) =
      (if i = j then shift pos k else 0) := by
    by_cases he : i = j <;> cases pos <;> simp [he, shift]
  rw [show (if i = j then (((a k k).1 : ℝ) : ℂ) * (shift pos k : ℂ) else 0) =
      (((a k k).1 : ℝ) : ℂ) * (↑(if i = j then shift pos k else 0 : ℝ)) by
      split <;> simp, ← hh]
  apply Complex.ext <;>
    simp only [reduceAt, embed, err, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Int.tmod_def, Int.cast_add, Int.cast_sub,
      Int.cast_mul] <;> ring

end WeightedHilbert.Pencil
