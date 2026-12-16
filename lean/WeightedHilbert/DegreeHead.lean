import WeightedHilbert.DegreeBlocks
import WeightedHilbert.DegreeRow
import WeightedHilbert.LowerBound

/-!
# Leading coefficient and the two common levels

The exceptional coordinate is the pair of added coordinates. The
other normalized diagonal entries must be distinct across lengths.
In the exceptional row the remaining scalar is (42*44 - 43*43) * 42!.
-/
noncomputable section
namespace WeightedHilbert.Degree
open Matrix Polynomial Radix

def corner : (Nodes 42 × Nodes 43) := (none,none)

def exceptional {K : Type} [Field K] (I : K) : (Nodes 42 × Nodes 43) → K
  | (none, some _) => I
  | (some _, none) => I
  | _ => 0

variable {K : Type} [Field K] {I : K}

lemma head_formula (hI : I^2 = -1) (s : (Nodes 42 × Nodes 43)) :
    atI I hI (offPair left right s corner) =
      -(atI I hI (diagPair left right s) * exceptional I s) := by
  rw [offPair_at, diagPair_at]
  rcases s with ⟨(_|i),(_|j)⟩ <;> simp [exceptional, corner,left,right,block]

lemma last_formula (hI : I^2 = -1) :
    (∑ s, atI I hI (offPair left right corner s) * exceptional I s) = -(fac:K) := by
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  simp only [Fintype.sum_option,offPair_at,corner,exceptional,left,right,block,Matrix.of_apply]
  simp [Finset.sum_const]
  linear_combination (fac:K) * hI

def diagonalTest (p : ℕ) : Prop :=
  red p fac ≠ 0 ∧ ∀ i : Nodes 42, ∀ j : Nodes 43,
    (i,j) ≠ corner → red p (left.d i - right.d j) ≠ 0

instance (p : ℕ) : Decidable (diagonalTest p) := by unfold diagonalTest; infer_instance

lemma red_ne_zero {p : ℕ} [CharP K p] (hp : 0 < p) (b : ℤ) (hb : red p b ≠ 0) :
    (b:K) ≠ 0 := by
  rw [← red_cast hp]
  intro he
  exact hb (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff K p _).mp he) (red_lt hp b))

lemma head_invertible {p : ℕ} [CharP K p] (hp : 0 < p) (hI : I^2 = -1)
    (hd : diagonalTest p) :
    (headMatrix corner (atI I hI ∘ diagPair left right)
      ((offPair left right).map (atI I hI))).det ≠ 0 := by
  apply head_ne_zero (h := exceptional I)
  · rintro ⟨i,j⟩ hij
    rw [Function.comp_apply,diagPair_at]
    exact_mod_cast red_ne_zero (K := K) hp _ (hd.2 i j hij)
  · rw [Matrix.map_apply,offPair_at]
    simp [corner,left,right,block]
  · exact fun i _ => head_formula hI i
  · simp only [Matrix.map_apply,last_formula]
    exact neg_ne_zero.mpr (red_ne_zero hp _ hd.1)

theorem degree_from_witness {p : ℕ} [CharP K p] {F : Type} [Field F] [Algebra K F]
    (hp : 0 < p) (hd : diagonalTest p)
    (s : ℤ) (hI : (s:K)^2 = -1)
    {T Z : F} {U : Nodes 42 → F} {V : Nodes 43 → F} (hU : U ≠ 0) (hV : V ≠ 0)
    (h₁ : left.Solves (s:F) T Z U) (h₂ : right.Solves (s:F) T Z V)
    (h₃ : LargeDegree K Z 1890) :
    (minpoly ℚ answer).natDegree = 1890 := by
  obtain ⟨a,h⟩ := crossing_exists
  obtain ⟨u,hu,h₄⟩ := block_at_curve (by decide) (by decide) h.pos h.left 44
  obtain ⟨v,hv,h₅⟩ := block_at_curve (by decide) (by decide) h.pos h.right 43
  have h : (43:ℤ)*(fac:ℂ)*((43:ℕ)+1:ℂ)*a = (44:ℤ)*(fac:ℂ)*((42:ℕ)+1:ℂ)*a := by
    push_cast
    ring
  rw [h] at h₅
  have ha := head_invertible hp hI hd
  refine degree_from_blocks (K := K) (F := F) (b := left) (c := right) (o := corner)
    (d := 1890) (u := answer) (z' := Z) (t' := T) hI s rfl ?_ (by decide) ?_ ?_ ?_
    hu hv h₄ h₅ hU hV ?_ ?_ h₃
  · simp [Nodes]
  · apply QuadraticAlgebra.ext <;> simp [diagPair,corner,left,right,block]
  · apply QuadraticAlgebra.ext <;> simp [offPair,corner,left,right,block]
  · exact ha
  · simpa using h₁
  · simpa using h₂

end WeightedHilbert.Degree
