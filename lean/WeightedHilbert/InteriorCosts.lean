import WeightedHilbert.Interior
import WeightedHilbert.Levels

/-!
# A block containing a given point is unique

The two small spacings just outside a block prevent either end from
lying strictly inside another such block. Consequently the length,
and hence the allowance at the point, is well-defined.
-/
noncomputable section
namespace WeightedHilbert.Strings
open Classical

variable {n m k : ℕ} {b : Fin n → ℝ} {s x l r : Fin n} {t : ℝ}

lemma CloseInside.left_boundary (hb : ∀ i, 0 < b i)
    (h : CloseInside b l r) (hx : ToLeft b x) (he : x ≤ r) : x ≤ l := by
  by_contra! hl
  obtain ⟨i,hi,hs⟩ := hx
  have hc := (h i x (by omega) hi he).trans_le (min_le_left _ _)
  have hv := mul_le_mul_of_nonneg_left (le_max_right (b i) (b x)) eta_pos.le
  exact (mul_lt_mul_of_pos_right (sigma_lt_rho.trans rho_lt_eta) (hb x)).not_ge
    (hv.trans (hc.trans hs).le)

lemma CloseInside.right_boundary (hb : ∀ i, 0 < b i)
    (h : CloseInside b l r) (hx : ToRight b x) (he : l ≤ x) : r ≤ x := by
  by_contra! hr
  obtain ⟨i,hi,hs⟩ := hx
  have hc := (h x i he hi (by omega)).trans_le (min_le_right _ _)
  have hv := mul_le_mul_of_nonneg_left (le_max_left (b x) (b i)) eta_pos.le
  exact (mul_lt_mul_of_pos_right (sigma_lt_rho.trans rho_lt_eta) (hb x)).not_ge
    (hv.trans (hc.trans hs).le)

theorem InteriorLength.unique (hb : ∀ i, 0 < b i)
    (h : InteriorLength b s m) (h' : InteriorLength b s k) : m = k := by
  obtain ⟨l,r,_,_,hl,hr,he,ha,hd,hc⟩ := h
  obtain ⟨l',r',_,_,hl',hr',he',ha',hd',hc'⟩ := h'
  have el := le_antisymm (hc'.left_boundary hb ha (hl.trans hr'))
    (hc.left_boundary hb ha' (hl'.trans hr))
  have er := le_antisymm (hc.right_boundary hb hd' (hl.trans hr'))
    (hc'.right_boundary hb hd (hl'.trans hr))
  omega

def siteLevel (b : Fin n → ℝ) (t : ℝ) (i : Fin n) :=
  if InteriorLength b i 42 then curve 42 t
  else if InteriorLength b i 43 then curve 43 t else tabLevel

lemma min_site (ht : TestPoint t) (b : Fin n → ℝ) (s : Fin n) : tabLevel ≤ siteLevel b t s := by
  unfold siteLevel
  split_ifs
  · exact (small_level.trans (ht.digits 42 (Or.inl rfl)).1).le
  · exact (small_level.trans (ht.digits 43 (Or.inr rfl)).1).le
  · exact le_rfl

lemma InteriorLength.level (hb : ∀ i, 0 < b i) (h : InteriorLength b s m) :
    siteLevel b t s = regularLevel m t := by
  unfold siteLevel
  split_ifs with h₁ h₂
  · rw [h.unique hb h₁]
    simp [regularLevel]
  · rw [h.unique hb h₂]
    simp [regularLevel]
  · have hneq : ¬ (m = 42 ∨ m = 43) := by
      rintro (rfl|rfl)
      · exact h₁ h
      · exact h₂ h
    exact (if_neg hneq).symm

end WeightedHilbert.Strings
