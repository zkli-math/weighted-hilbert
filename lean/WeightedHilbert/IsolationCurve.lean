import WeightedHilbert.IsolationSpecial
import WeightedHilbert.LowerBound

/-!
# Identifying the common root with the top eigenvalues

The parameter cell 964 has a strict anchor for each of the two curves,
at opposite endpoints. A level below the top at a singular point would
therefore be attained again within that same cell.
-/
noncomputable section
open Set Polynomial
namespace WeightedHilbert.Isolation
open Algebraic

variable {n : ℕ} {t x : ℝ}

lemma anchor_interval : interval 964 = Ioo (964/1000 : ℝ) (965/1000) := by
  norm_num [interval]

lemma left_anchor (hx : x ∈ band) : curve 42 (964/1000) < x := by
  have h := strict_curve_lt (by decide : 0 < 42) Pencil.anchor42
  exact h.trans_le (by norm_num; exact hx.1)

lemma right_anchor (hx : x ∈ band) : curve 43 (965/1000) < x := by
  have h := strict_curve_lt (by decide : 0 < 43) Pencil.anchor43
  exact h.trans_le (by norm_num; exact hx.1)

lemma answer_mem_band : answer ∈ band := by
  obtain ⟨h₁,h₂⟩ := answer_decimal
  constructor <;> linarith only [h₁,h₂]

lemma equality_at_anchor {f : ℝ → ℝ} {l r : ℝ} (hpos : 0 < l)
    (hf : ContinuousOn f (Ioi 0)) (ht : t ∈ Ioo l r)
    (ha : f l < x ∨ f r < x) (hx : x ≤ f t)
    (hu : ∀ u ∈ Ioo l r, f u = x → u = t) : f t = x := by
  refine le_antisymm (le_of_not_gt ?_) hx
  intro hgt
  rcases ha with hl | hr
  · obtain ⟨u,hu',he⟩ := intermediate_value_Ioo ht.1.le
      (hf.mono (fun _ hw => hpos.trans_le hw.1)) (show x ∈ Ioo (f l) (f t) from ⟨hl,hgt⟩)
    exact hu'.2.ne (hu u ⟨hu'.1,hu'.2.trans ht.2⟩ he)
  · obtain ⟨u,hu',he⟩ := intermediate_value_Ioo' ht.2.le
      (hf.mono (fun _ hw => (hpos.trans ht.1).trans_le hw.1))
      (show x ∈ Ioo (f r) (f t) from ⟨hr,hgt⟩)
    exact hu'.1.ne' (hu u ⟨ht.1.trans hu'.1,hu'.2⟩ he)

theorem Specialization.top (h : Specialization) (hn : n = 42 ∨ n = 43)
    (hx : x ∈ band) (ht : t ∈ interval 964)
    (hp : Accounts n (P_special n (x:ℂ))) (hz : (P_special n (x:ℂ)).eval (t:ℂ) = 0) :
    curve n t = x := by
  have hn' : 0 < n := by omega
  have hl := level_le_curve hn' ((h.zero_iff n (interval_pos ht) x).mp hz)
  have ha : curve n (964/1000) < x ∨ curve n (965/1000) < x := by
    rcases hn with rfl | rfl
    · exact Or.inl (left_anchor hx)
    · exact Or.inr (right_anchor hx)
  have huniq := hp.unique 964 (cells_anchor hn)
  refine equality_at_anchor (by norm_num : (0:ℝ)<964/1000)
    (curve_continuous hn') (anchor_interval ▸ ht) ha hl ?_
  intro u hu he
  rw [← anchor_interval] at hu
  exact huniq.unique ⟨hu,h.curve_root hn' (interval_pos hu) he⟩ ⟨ht,hz⟩

theorem Specialization.common_level (h : Specialization) (hs : SignTests)
    (hx : x ∈ band) {z : ℂ} (h₁ : (P_special 42 (x:ℂ)).eval z = 0)
    (h₂ : (P_special 43 (x:ℂ)).eval z = 0) :
    ∃ t ∈ interval 964, (t:ℂ) = z ∧ curve 42 t = x ∧ curve 43 t = x := by
  have hc := h.accounts hs (n:=42) (Or.inl rfl) hx
  have hd := h.accounts hs (n:=43) (Or.inr rfl) hx
  obtain ⟨t,ht,rfl⟩ := common hc hd h₁ h₂
  exact ⟨t,ht,rfl,h.top (Or.inl rfl) hx ht hc h₁,h.top (Or.inr rfl) hx ht hd h₂⟩

/-- Convexity makes the maximum of the two curves minimal at this
common level. This argument uses opposite anchors, without requiring
an a priori location sharper than the cell. -/
theorem level_eq_answer (hx : x ∈ band) (ht : t ∈ interval 964)
    (h₁ : curve 42 t = x) (h₂ : curve 43 t = x) : x = answer := by
  obtain ⟨a,h⟩ := crossing_exists
  have hu := h.le t (interval_pos ht)
  rw [envelope,h₁,h₂,max_self] at hu
  apply le_antisymm _ hu
  rw [anchor_interval] at ht
  rcases lt_trichotomy a t with ha|ha|ha
  · have hm := (curve_convex (by decide : 0 < 43)).slope_mono_adjacent
      (x:=a) h.pos (z:=965/1000) (by norm_num) ha ht.2
    have hneg := div_neg_of_neg_of_pos
      (sub_neg.mpr ((right_anchor hx).trans_eq h₂.symm)) (sub_pos.mpr ht.2)
    have hle := (div_lt_iff₀ (sub_pos.mpr ha)).mp (hm.trans_lt hneg)
    linarith only [hle,h.right,h₂]
  · exact (h₁.symm.trans ((congrArg (curve 42) ha).symm.trans h.left)).le
  · have hm := (curve_convex (by decide : 0 < 42)).slope_mono_adjacent
      (x:=964/1000) (by norm_num) (z:=a) h.pos ht.1 ha
    have hpos := div_pos (sub_pos.mpr ((left_anchor hx).trans_eq h₁.symm)) (sub_pos.mpr ht.1)
    have hle := (lt_div_iff₀ (sub_pos.mpr ha)).mp (hpos.trans_le hm)
    linarith only [hle,h.left,h₁]

theorem Specialization.answer_zero (h : Specialization) : aeval answer answerPolynomial = 0 := by
  obtain ⟨a,ha⟩ := crossing_exists
  exact (h.resultant answer).mpr ⟨a,
    h.curve_root (by decide : 0 < 42) ha.pos ha.left,
    h.curve_root (by decide : 0 < 43) ha.pos ha.right⟩

theorem Specialization.isolated (h : Specialization) (hs : SignTests) (hx : x ∈ band) :
    aeval x answerPolynomial = 0 ↔ x = answer := by
  constructor
  · intro hz
    obtain ⟨z,h₁,h₂⟩ := (h.resultant x).mp hz
    obtain ⟨_,ht,_,h₁',h₂'⟩ := h.common_level hs hx h₁ h₂
    exact level_eq_answer hx ht h₁' h₂'
  · rintro rfl
    exact h.answer_zero

end WeightedHilbert.Isolation
