import WeightedHilbert.BearingCover

/-!
# Summing increments on disjoint intervals

An increasing function on each exterior ray of a row can give nonnegative
values on the left and nonpositive values on the right. In this case the
images of all the other intervals have disjoint interiors inside the single
interval between its two endpoint values. The resulting inequality allows
touching endpoints.
-/
noncomputable section
namespace WeightedHilbert.Bearing.Fill
open Profile Finset
open scoped Classical

lemma sum_width {ι : Type} (S : Finset ι) (l r : ι → ℝ)
    (hlen : ∀ i ∈ S, l i ≤ r i)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i ≤ l j ∨ r j ≤ l i)
    {L R : ℝ} (hLR : L ≤ R) (hbox : ∀ i ∈ S, L ≤ l i ∧ r i ≤ R) :
    ∑ i ∈ S, (r i - l i) ≤ R-L := by
  induction S using Finset.strongInductionOn generalizing L with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hn
    · rw [he,sum_empty]
      exact sub_nonneg.mpr hLR
    obtain ⟨i,hi,hmin⟩ := S.exists_min_image (fun j => l j + r j) hn
    have hleft := (hbox i hi).1
    have hright := (hbox i hi).2
    have hsub := erase_subset i S
    have hrec := ih (S.erase i) (erase_ssubset hi)
      (fun j hj => hlen j (hsub hj))
      (fun j hj k hk => hsep j (hsub hj) k (hsub hk)) hright
    have hbox' : ∀ j ∈ S.erase i, r i ≤ l j ∧ r j ≤ R := by
      intro j hj
      have hj' := hsub hj
      refine ⟨?_,(hbox j hj').2⟩
      rcases hsep i hi j hj' (Ne.symm (mem_erase.mp hj).1) with h|h
      · exact h
      linarith only [hmin j hj',h,hlen i hi,hlen j hj']
    rw [← add_sum_erase S _ hi]
    linarith only [hleft,hrec hbox']

variable {k l m n : ℕ} {A : Row k} {B : Row l} {E : Row m}
    {b x : Fin n → ℝ} {s : Finset (Block b)}

lemma site_interior (hB : Sound B) (i : Fin l) :
    B.left < B.x i ∧ B.x i < B.right := by
  constructor <;> linarith only [hB.hp, hB.lo i,hB.hi i]

lemma row_length (hA : Sound A) : 2 * A.h ≤ A.right - A.left := by
  let i : Fin k := ⟨0, by have := hA.active; omega⟩
  linarith only [hA.lo i,hA.hi i]

lemma row_order (hA : Sound A) : A.left ≤ A.right := by
  linarith only [hA.hp,row_length hA]

lemma row_upper (hA : Sound A) : A.right - A.left ≤ 45*A.h := by
  have h₁ : A.err * A.h ≤ (1/10^6)*A.h :=
    mul_le_mul_of_nonneg_right hA.small hA.hp.le
  have h₂ : (k:ℝ) + 1 ≤ 44 := by exact_mod_cast (show k+1 ≤ 44 by have := hA.active; omega)
  linarith only [h₁, (abs_le.mp hA.extent).2, mul_le_mul_of_nonneg_left h₂ hA.hp.le, hA.hp]

structure Potential (B : Row l) (f : ℝ → ℝ) : Prop where
  low : ∀ {z w}, z ≤ w → w ≤ B.left → f z ≤ f w
  high : ∀ {z w}, B.right ≤ z → z ≤ w → f z ≤ f w
  pos : ∀ {z}, z ≤ B.left → 0 ≤ f z
  neg : ∀ {z}, B.right ≤ z → f z ≤ 0

namespace Potential

variable {f : ℝ → ℝ} (hf : Potential B f)
include hf

lemma cross {z w} (hz : z ≤ B.left) (hw : B.right ≤ w) : f w ≤ f z :=
  (hf.neg hw).trans (hf.pos hz)

lemma image (hA : Sound A) (h : apart A B) :
    f B.right ≤ f A.left ∧ f A.left ≤ f A.right ∧ f A.right ≤ f B.left := by
  rcases h with h|h
  · exact ⟨hf.cross ((row_order hA).trans h) le_rfl, hf.low (row_order hA) h, hf.low h le_rfl⟩
  · exact ⟨hf.high le_rfl h, hf.high h (row_order hA), hf.cross le_rfl (h.trans (row_order hA))⟩

lemma separate (hA : Sound A) (hE : Sound E) (ha : apart A B) (he : apart E B) (h : apart A E) :
    f A.right ≤ f E.left ∨ f E.right ≤ f A.left := by
  have ao := row_order hA
  have eo := row_order hE
  rcases ha with ha|ha <;> rcases he with he|he
  · rcases h with h|h
    · exact Or.inl (hf.low h (eo.trans he))
    · exact Or.inr (hf.low h (ao.trans ha))
  · exact Or.inr (hf.cross (ao.trans ha) (he.trans eo))
  · exact Or.inl (hf.cross (eo.trans he) (ha.trans ao))
  · rcases h with h|h
    · exact Or.inl (hf.high (ha.trans ao) h)
    · exact Or.inr (hf.high (he.trans eo) h)

end Potential

variable {T : Block b}

lemma exterior_bound (h : Layout x b s) (ht : T ∈ s) {t : Finset (Block b)}
    (hsub : t ⊆ s.erase T) {f : ℝ → ℝ} (hf : Potential (row x T) f) :
    ∑ A ∈ t, (f (row x A).right - f (row x A).left) ≤
      f (row x T).left - f (row x T).right := by
  have hs (A) (hA : A ∈ t) := (mem_erase.mp (hsub hA)).2
  have ha (A) (hA : A ∈ t) :=
    h.disjoint A (hs A hA) T ht (mem_erase.mp (hsub hA)).1
  have hi (A) (hA : A ∈ t) := hf.image (h.regular A (hs A hA)) (ha A hA)
  apply sum_width t (fun A => f (row x A).left) (fun A => f (row x A).right)
  · exact fun A hA => (hi A hA).2.1
  · intro A hA E hE hne
    exact hf.separate (h.regular A (hs A hA)) (h.regular E (hs E hE))
      (ha A hA) (ha E hE) (h.disjoint A (hs A hA) E (hs E hE) hne)
  · exact hf.cross le_rfl le_rfl
  · exact fun A hA => ⟨(hi A hA).1,(hi A hA).2.2⟩

def distant (x : Fin n → ℝ) (s : Finset (Block b)) (T : Block b) : Finset (Block b) :=
  (s.erase T).filter fun A => 2 * (row x A).h ≤ dist (row x A) (row x T)

def uncovered (x : Fin n → ℝ) (s : Finset (Block b)) (T : Block b) (f : ℝ → ℝ) :=
  f (row x T).left - f (row x T).right -
    ∑ A ∈ distant x s T, (f (row x A).right - f (row x A).left)

lemma uncovered_nn (h : Layout x b s) (ht : T ∈ s) {f : ℝ → ℝ}
    (hf : Potential (row x T) f) : 0 ≤ uncovered x s T f :=
  sub_nonneg.mpr (exterior_bound h ht (filter_subset _ _) hf)

lemma uncovered_add (x : Fin n → ℝ) (s : Finset (Block b)) (T : Block b) (f g : ℝ → ℝ) :
    uncovered x s T (fun z => f z + g z) = uncovered x s T f + uncovered x s T g := by
  simp only [uncovered,sum_sub_distrib,sum_add_distrib]
  ring

lemma uncovered_sub (x : Fin n → ℝ) (s : Finset (Block b)) (T : Block b) (f g : ℝ → ℝ) :
    uncovered x s T (fun z => f z - g z) = uncovered x s T f - uncovered x s T g := by
  simp only [uncovered,sum_sub_distrib]
  ring

lemma uncovered_mul (x : Fin n → ℝ) (s : Finset (Block b)) (T : Block b) (c : ℝ) (f : ℝ → ℝ) :
    uncovered x s T (fun z => c*f z) = c * uncovered x s T f := by
  simp only [uncovered,sum_sub_distrib,← mul_sum]
  ring

end WeightedHilbert.Bearing.Fill
