import WeightedHilbert.CellForm

/-!
# The same array in the proposed coordinates

No invertibility hypothesis on the proposed columns is used. The
nonvanishing of the determinants at the endpoints forces it.
-/
noncomputable section
namespace WeightedHilbert.Cells
open Matrix ComplexConjugate
open Pencil (GI embed)
variable {n : ℕ} {V : Seeds}

private lemma embed_add (p q : GI) : embed (add p q) = embed p + embed q := by
  apply Complex.ext <;> simp [embed, add]

private lemma embed_scale (c : ℤ) (p : GI) : embed (scale c p) = c * embed p := by
  apply Complex.ext <;> simp [embed,scale]

private lemma embed_mul (p q : GI) : embed (mul p q) = embed p * embed q := by
  apply Complex.ext <;> simp [embed, mul]

private lemma embed_bar (p : GI) : embed (bar p) = star (embed p) := by
  apply Complex.ext <;> simp [embed,bar]

private lemma embed_real {p : GI} (h : p.2 = 0) : embed p = (p.1:ℂ) := by
  apply Complex.ext <;> simp [embed,h]

private lemma embed_total (f : ℕ → GI) :
    embed (total f (n+1)) = ∑ i : Index n, embed (f (idx i)) := by
  rw [sum_idx (fun j => embed (f j))]
  suffices ∀ k, embed (total f k) = ∑ j ∈ Finset.range k, embed (f j) from this _
  intro k
  induction k with
  | zero =>
    change embed (0,0) = _
    simp [embed_pair]
  | succ k ih =>
    change embed (add (total f k) (f k)) = _
    rw [embed_add,ih,Finset.sum_range_succ]

def columns (n : ℕ) (V : Seeds) : Matrix (Index n) (Index n) ℂ :=
  .of fun i j => embed (seed V (idx j) (idx i))

lemma action_eq (V : Seeds) (k i : Index n) :
    embed (action n (seed V (idx i)) (idx k)) = (constant n * columns n V) k i := by
  rw [action, embed_total, Matrix.mul_apply]
  simp only [embed_mul, constant,columns,of_apply]

lemma c_eq (h : OK n V) (i j : Index n) :
    (c n V i j : ℂ) = ((constant n * columns n V)ᴴ * columns n V) i j := by
  rw [c,Complex.ofReal_intCast,← embed_real (real_part h i j).1, C,inner,embed_total,
    Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [embed_mul,embed_bar,action_eq,conjTranspose_apply]
  rfl

lemma t_eq (h : OK n V) (i j : Index n) :
    (t n V i j : ℂ) = ((slopes n * columns n V)ᴴ * columns n V) i j := by
  rw [t,Complex.ofReal_intCast,← embed_real (real_part h i j).2.1, T,inner,embed_total,
    Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [embed_mul,embed_bar,embed_scale,conjTranspose_apply,slopes,diagonal_mul]
  rfl

lemma w_eq (h : OK n V) (i j : Index n) :
    (w n V i j : ℂ) = ((weights n * columns n V)ᴴ * columns n V) i j := by
  rw [w,Complex.ofReal_intCast,← embed_real (real_part h i j).2.2, S,inner,embed_total,
    Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [embed_mul,embed_bar,embed_scale,conjTranspose_apply,weights,diagonal_mul]
  rfl

theorem transform (h : OK n V) (hn : n ≤ 43) (k : ℕ) (x : ℝ) :
    Complex.ofRealHom.mapMatrix (matrix n V k (level x)) =
    (((H:ℂ) • Algebraic.border n (((k:ℝ)/1000):ℂ) (x:ℂ)) * columns n V)ᴴ * columns n V := by
  rw [← scaled_eq hn]
  simp only [Matrix.add_mul,Matrix.smul_mul,conjTranspose_add,conjTranspose_smul,
    star_mul',star_natCast,star_ofNat,Complex.star_def,Complex.conj_ofReal]
  apply Matrix.ext
  intro i j
  rw [RingHom.mapMatrix_apply,map_apply]
  change ((c n V i j + 2*(k:ℝ)*t n V i j + level x * w n V i j : ℝ) : ℂ) = _
  push_cast
  rw [c_eq h,t_eq h,w_eq h]
  simp

end WeightedHilbert.Cells
