import WeightedHilbert.PairData
import WeightedHilbert.Pair
import WeightedHilbert.PencilBasic

/-!
# A standalone check of the forty-place lower bound

The four real quantities are multiplied by the same integer D. The
sum over frequencies uses both orders of each off-diagonal pair.
We check divisibility, the sign before squaring and one strict
integer comparison. All reductions take place in the kernel.
-/

noncomputable section
open ComplexConjugate
namespace WeightedHilbert.Pair.Integer
variable {n : ℕ}

abbrev Data := Array (ℤ × ℤ)

def D : ℤ := 9419588158802421600
def target : ℤ := 31581133491378037656915644462779165875058
def scale : ℤ := 10^40

def x (z : Data) (i : Fin n) : ℤ := z[i.val]!.1
def y (z : Data) (i : Fin n) : ℤ := z[i.val]!.2
def vec (n : ℕ) (z : Data) (i : Fin n) : ℂ := ⟨x z i, y z i⟩
def unit (z : Data) (i : Fin n) : ℤ := (x z i)^2 + (y z i)^2
def diff (i j : Fin n) : ℤ := (i.val:ℤ)-j.val
def entry (z : Data) (i j : Fin n) : ℤ :=
  (y z i*x z j - x z i*y z j) * (D / diff i j)
def extent (z : Data) (i : Fin n) : ℤ :=
  (D / (i.val+1:ℤ) + D / (n-i.val:ℤ)) * unit z i

def w (n : ℕ) (z : Data) : ℤ := D * ∑ i : Fin n, unit z i
def h (n : ℕ) (z : Data) : ℤ := ∑ i : Fin n, ∑ j : Fin n, entry z i j
def b (n : ℕ) (z : Data) : ℤ :=
  (D / (n+1:ℤ)) * ((∑ i : Fin n, x z i)^2 + (∑ i : Fin n, y z i)^2)
def d (n : ℕ) (z : Data) : ℤ := ∑ i : Fin n, extent z i

structure Divides (n : ℕ) : Prop where
  length : (D / (n+1:ℤ)) * (n+1:ℤ) = D
  left : ∀ i : Fin n, (D / (i.val+1:ℤ)) * (i.val+1:ℤ) = D
  right : ∀ i : Fin n, (D / (n-i.val:ℤ)) * (n-i.val:ℤ) = D
  pairs : ∀ i j : Fin n, diff i j ≠ 0 → D / diff i j * diff i j = D

lemma quotient (l : ℤ) (hl : l ≠ 0 → D/l*l = D) :
    ((D/l:ℤ):ℝ) = (D:ℝ)/l := by
  by_cases ht : l = 0
  · simp [ht]
  rw [eq_div_iff (by exact_mod_cast ht : (l:ℝ) ≠ 0)]
  exact_mod_cast hl ht

lemma unit_eq (z : Data) (i : Fin n) :
    mass (vec n z) i = (unit z i:ℝ) := by
  simp only [mass, vec, Complex.normSq_apply, unit]
  push_cast
  ring

lemma w_eq (n : ℕ) (z : Data) : (w n z : ℝ) = D*W (vec n z) := by
  simp only [w, W, unit_eq, Int.cast_mul, Int.cast_sum]

lemma b_eq (hd : Divides n) (z : Data) : (b n z : ℝ) = D*B (vec n z) := by
  rw [b,Int.cast_mul,quotient _ (fun _ => hd.length), B,Complex.normSq_apply,
    Complex.re_sum,Complex.im_sum]
  simp only [vec]
  push_cast
  ring

lemma extent_eq (hd : Divides n) (z : Data) (i : Fin n) :
    (extent z i:ℝ) = (D:ℝ)*(endWeight n i * mass (vec n z) i) := by
  rw [unit_eq,extent,Int.cast_mul,Int.cast_add,quotient _ (fun _ => hd.left i),
    quotient _ (fun _ => hd.right i),endWeight]
  push_cast
  ring

lemma d_eq (hd : Divides n) (z : Data) : (d n z : ℝ) = D*diag n (vec n z) := by
  simp only [d, diag, Int.cast_sum, Finset.mul_sum, extent_eq hd]

lemma entry_eq (hd : Divides n) (z : Data) (i j : Fin n) :
    (entry z i j:ℝ) = (D:ℝ) * (Complex.I * conj (vec n z i) * vec n z j /
      ((grid n i - grid n j : ℝ) : ℂ)).re := by
  rw [entry,Int.cast_mul,quotient _ (hd.pairs i j),Complex.div_ofReal_re,
    grid,grid,add_sub_add_right_eq_sub]
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.I_re,Complex.I_im,vec,diff]
  push_cast
  ring

lemma h_eq (hd : Divides n) (z : Data) : (h n z : ℝ) = D*H (grid n) (vec n z) := by
  simp only [h,H,cForm,Complex.re_sum,Finset.mul_sum,Int.cast_sum,entry_eq hd]

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option Elab.async false

lemma divides42 : Divides 42 := by constructor <;> decide +kernel
lemma divides43 : Divides 43 := by constructor <;> decide +kernel

def WZ := w 42 u + w 43 v
def HZ := h 42 u + h 43 v
def VZ := d 42 u + d 43 v
def BZ := b 42 u + b 43 v
def gap := target*WZ-scale*HZ

theorem check : 0 < WZ ∧ 0 < gap ∧ gap^2 < 4*VZ*BZ*scale^2 := by decide +kernel

end WeightedHilbert.Pair.Integer
