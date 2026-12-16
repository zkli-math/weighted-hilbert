import WeightedHilbert.LowerBound

/-!
# An optional certificate at any precision

Two tests at each of two levels suffice once the anchor comparisons
are known. The input is entirely arbitrary, including its denominator.
Only the indicated inequalities and the four Boolean checks are used.
-/

noncomputable section
open Set
namespace WeightedHilbert.Pencil

theorem enclose {t l u : ℝ} (ht : 964/1000 < t) (ht' : t < 965/1000)
    (hl : 31581133/10^7 < l)
    (h42 : l < curve 42 t) (h43 : l < curve 43 t)
    (g42 : curve 42 t < u) (g43 : curve 43 t < u) :
    l < answer ∧ answer < u := by
  obtain ⟨a,h⟩ := crossing_exists
  have ht₀ : 0 < t := lt_trans (by norm_num) ht
  refine ⟨?_,(h.le t ht₀).trans_lt (max_lt g42 g43)⟩
  rcases lt_trichotomy a t with hlt | he | hgt
  · have hh := (curve_convex (by decide : 0 < 43)).slope_mono_adjacent
      (x := a) h.pos (z := 965/1000) (by norm_num) hlt ht'
    have hs : (curve 43 (965/1000) - curve 43 t) / (965/1000-t) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr
        ((strict_curve_lt (by decide) anchor43).trans (hl.trans h43))) (sub_pos.mpr ht')
    have := (div_lt_iff₀ (sub_pos.mpr hlt)).mp (hh.trans_lt hs)
    linarith only [this,h43,h.right]
  · exact h42.trans_eq (he ▸ h.left)
  · have hh := (curve_convex (by decide : 0 < 42)).slope_mono_adjacent
      (x := 964/1000) (by norm_num : 0 < (964:ℝ)/1000) (z := a) h.pos ht hgt
    have hs : 0 < (curve 42 t - curve 42 (964/1000)) / (t-964/1000) :=
      div_pos (sub_pos.mpr
        ((strict_curve_lt (by decide) anchor42).trans (hl.trans h42))) (sub_pos.mpr ht)
    have := (lt_div_iff₀ (sub_pos.mpr hgt)).mp (hs.trans_le hh)
    linarith only [this,h42,h.left]

theorem enclose_integers (t l u q : ℤ) (ht : 0 < t) (hq : 0 < q)
    (ht₁ : 964*q < 1000*t) (ht₂ : 1000*t < 965*q) (hl : 31581133*q < 10^7*l)
    (h42 : verify false (start 42 t l q multiple) 41 = true)
    (h43 : verify false (start 43 t l q multiple) 42 = true)
    (g42 : verify true (start 42 t u q multiple) 41 = true)
    (g43 : verify true (start 43 t u q multiple) 42 = true) :
    (l:ℝ)/q < answer ∧ answer < (u:ℝ)/q := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  refine enclose (t := (t:ℝ)/q) ?_ ?_ ?_
    (exceeds_lt_curve (by decide) (exceeds_of_check (k := 41) (by decide) t l q ht hq h42))
    (exceeds_lt_curve (by decide) (exceeds_of_check (k := 42) (by decide) t l q ht hq h43))
    (strict_curve_lt (by decide) (strict_of_check (k := 41) (by decide) t u q ht hq g42))
    (strict_curve_lt (by decide) (strict_of_check (k := 42) (by decide) t u q ht hq g43))
  · rw [div_lt_div_iff₀ (by norm_num) hq',mul_comm (t:ℝ)]
    exact_mod_cast ht₁
  · rw [div_lt_div_iff₀ hq' (by norm_num),mul_comm (t:ℝ)]
    exact_mod_cast ht₂
  · rw [div_lt_div_iff₀ (by norm_num) hq',mul_comm (l:ℝ)]
    exact_mod_cast hl

end WeightedHilbert.Pencil
