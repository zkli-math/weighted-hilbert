import WeightedHilbert.GapBudget

/-!
# Applying the regular estimates before fully shortening a gap

At a retained gap each ratio can now be strictly less than one.
The two differential comparisons were proved over just this range.
-/
noncomputable section
open Set
namespace WeightedHilbert.Gap
open Strings Stopping Regular
open scoped Classical

variable {n : ℕ} {b : Fin n → ℝ} {x : Fin n} {E : Ends} {a p q δ : ℝ}
  {s sb t tb : Ray}

structure Direction (s sb t tb : Ray) (p q δ : ℝ) : Prop where
  good : Good s p
  first : A s p + p * B t tb q q ≤ s.T - discount s sb δ
  tail : Tail s t tb p q

theorem same (hg : Good s p) (hf : First s t tb p q) (ht : Tail s t tb p q)
    (hd : discount s sb δ = 0) : Direction s sb t tb p q δ := by
  refine ⟨hg,?_,ht⟩
  rw [hd,sub_zero]
  exact hf

theorem model {v : Fin n → ℂ} (h : ModelRows E a v)
    {i j : Fin n} (he : i.val+1 = j.val)
    (hp : p ∈ Icc η 1) (hq : q ∈ Icc η 1) (hδ : δ = 1-min p q) :
    let F := ray (mass v) (2*Real.pi*a)
    Direction (F i) (F i.rev) (F j) (F j.rev) p q δ := by
  let F := ray (mass v) (2*Real.pi*a)
  have hg := h.rows.good i p hp
  refine ⟨hg,?_,slide_tail hg (h.rows.slope i) (h.rows.next i j he p q hp hq).2⟩
  have h₁ : 0 ≤ δ := hδ.symm ▸ sub_nonneg.mpr ((min_le_left _ _).trans hp.2)
  have h₂ := (discount_bounds (F i) (F i.rev) h₁).2
  refine (RegularChanges.first_room h.maximal h.pos he (h.smooth i j he) hp hq).trans ?_
  apply sub_le_sub_left
  exact hδ ▸ h₂

theorem two_models (h : ModelGap E b a x s sb t tb) (hp : p ∈ Icc η 1)
    (hq : q ∈ Icc η 1) (hδ : δ = 1-min p q) :
    Direction s sb t tb p q δ ∧ Direction tb t sb s q p δ := by
  obtain ⟨k,i,j,v,hij,hv,_,hd⟩ := h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hd
  have hji : j.rev.val+1 = i.rev.val := by rw [Fin.val_rev,Fin.val_rev]; omega
  refine ⟨model hv hij hp hq hδ,?_⟩
  have hx := model hv hji hq hp (hδ.trans (by rw [min_comm]))
  simp only [Fin.rev_rev] at hx
  exact hx

/-- A comparable gap with at least one end outside the smaller budget. -/
def Keep (s t : ℝ) (r l r' l' : Ray) :=
  Similar s t ∧ ¬ (Modest r l ∧ Modest r' l')

def size (s t d : ℝ) (r l r' l' : Ray) :=
  if Keep s t r l r' l' then adjust s t d else max s t

theorem size_range {u v d : ℝ} (h : max u v ≤ d) :
    max u v ≤ size u v d s sb t tb ∧ size u v d s sb t tb ≤ d := by
  rw [size]
  split
  · rename_i hs; exact adjust_range hs.1 h
  · exact ⟨le_rfl,h⟩

theorem old_price {u v d : ℝ} (h : ¬ Keep u v s sb t tb) :
    discount s sb (loss u v d) = 0 ∧ discount t tb (loss u v d) = 0 := by
  by_cases hc : Similar u v
  · have both : Modest s sb ∧ Modest t tb := by
      by_contra hn; exact h ⟨hc,hn⟩
    simp only [discount,if_pos both.1,if_pos both.2,and_self]
  · unfold Similar at hc
    rw [loss,if_neg hc,discount_zero,discount_zero]
    exact ⟨rfl,rfl⟩

end WeightedHilbert.Gap
