import WeightedHilbert.Curve
import WeightedHilbert.Necessary

/-!
# The crossing argument of Section 4

Six strict finite comparisons suffice. The proof only uses convexity
and continuity. In particular, it does not differentiate eigenvalues
or assume that the two curves are smooth.
-/

noncomputable section
open Set
namespace WeightedHilbert

def envelope (t : ℝ) : ℝ := max (curve 42 t) (curve 43 t)

def answer : ℝ := sInf (envelope '' Ioi 0)

structure Crossing (a μ : ℝ) : Prop where
  pos : 0 < a
  left : curve 42 a = μ
  right : curve 43 a = μ
  unique : ∀ t : ℝ, 0 < t → t ≠ a → μ < envelope t
  digits : Pencil.L < μ ∧ μ < Pencil.L + Pencil.ε
  location : |a - Pencil.c| < 1 / 10^35

theorem envelope_bound_iff {a μ : ℝ} :
    envelope a ≤ μ ↔ TwoBound a μ := by
  rw [envelope, max_le_iff, TwoBound, modelBound_iff (by decide : 0 < 42),
    modelBound_iff (by decide : 0 < 43)]

namespace Crossing

variable {a μ : ℝ}

theorem at_min (h : Crossing a μ) : envelope a = μ := by
  rw [envelope,h.left,h.right,max_self]

theorem le (h : Crossing a μ) (t : ℝ) (ht : 0 < t) : μ ≤ envelope t := by
  by_cases he : t = a
  · rw [he,h.at_min]
  exact (h.unique t ht he).le

theorem least (h : Crossing a μ) : IsLeast (envelope '' Ioi 0) μ := by
  refine ⟨⟨a,h.pos,h.at_min⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact h.le t ht

theorem eq_answer (h : Crossing a μ) : μ = answer := h.least.csInf_eq.symm

theorem lower (h : Crossing a μ) {c : ℝ} (hc : Works c) : μ ≤ c := by
  obtain ⟨t, ht, ht'⟩ := hc.two
  exact (h.le t ht).trans (envelope_bound_iff.mpr ht')

theorem parameter (h : Crossing a μ) {t : ℝ} (ht : 0 < t) (hb : TwoBound t μ) : t = a := by
  by_contra hne
  exact (h.unique t ht hne).not_ge (envelope_bound_iff.mpr hb)

theorem strong (h : Crossing a μ) (hc : Works μ) : Strong a μ := by
  obtain ⟨t, ht, hstrong⟩ := insertion hc
  exact h.parameter ht hstrong.twoBound ▸ hstrong

theorem decimal (h : Crossing a μ) :
    (315811334913780376569 : ℝ) / 10^20 < μ ∧ μ < 315811334913780376570 / 10^20 :=
  ⟨lt_trans (by norm_num [Pencil.L]) h.digits.1,
    lt_trans h.digits.2 (by norm_num [Pencil.L,Pencil.ε])⟩

end Crossing

namespace Pencil

private def l : ℝ := 964/1000
private def r : ℝ := 965/1000
private def b : ℝ := 31581133/10^7
private def d : ℝ := 1/10^5

private theorem lc : l < c := by norm_num [l,c]
private theorem cr : c < r := by norm_num [c,r]
private theorem lp : 0 < l := by norm_num [l]
private theorem dp : 0 < d := by norm_num [d]
private theorem bL : b < L := by norm_num [b,L]

private theorem gap₁ : b + d * (c-l) < L := by norm_num [b,d,c,l,L]
private theorem gap₂ : b + d * (r-c) < L := by norm_num [b,d,r,c,L]

private theorem right_growth {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioi 0) f)
    (hl : f l < b) (hc : L < f c) {t : ℝ} (ht : c ≤ t) :
    L + d*(t-c) < f t := by
  rcases ht.eq_or_lt with he | ht
  · simpa [← he] using hc
  have h := hf.slope_mono_adjacent (x := l) lp (z := t) (lp.trans (lc.trans ht)) lc ht
  have hlc : d < (f c - f l) / (c-l) :=
    (lt_div_iff₀ (sub_pos.mpr lc)).mpr (by linarith [gap₁])
  have := (lt_div_iff₀ (sub_pos.mpr ht)).mp (hlc.trans_le h)
  linarith

private theorem left_growth {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioi 0) f)
    (hr : f r < b) (hc : L < f c) {t : ℝ} (ht : t ≤ c) (hp : 0 < t) :
    L + d*(c-t) < f t := by
  rcases ht.eq_or_lt with he | ht
  · simpa [he] using hc
  have h := hf.slope_mono_adjacent (x := t) hp (z := r) (hp.trans (ht.trans cr)) ht cr
  have hcr : (f r - f c) / (r-c) < -d :=
    (div_lt_iff₀ (sub_pos.mpr cr)).mpr (by linarith [gap₂])
  have := (div_lt_iff₀ (sub_pos.mpr ht)).mp (h.trans_lt hcr)
  linarith

/-- The two anchor comparisons force strictly opposite monotonicities
on the two exterior half-lines. -/
private theorem strict_outside {a μ : ℝ} (ha : a ∈ Ioo l r)
    (hl : curve 42 l < b) (hr : curve 43 r < b)
    (hlb : L < μ) (h1 : curve 42 a = μ) (h2 : curve 43 a = μ) :
    ∀ t : ℝ, 0 < t → t ≠ a → μ < envelope t := by
  intro t hp hne
  rcases lt_or_gt_of_ne hne with ht|ht
  · have h := (curve_convex (by decide : 0 < 43)).slope_mono_adjacent
      (x := t) hp (z := r) (lp.trans (lc.trans cr)) ht ha.2
    have hneg : (curve 43 r - curve 43 a) / (r-a) < 0 :=
      div_neg_of_neg_of_pos (by linarith [bL]) (sub_pos.mpr ha.2)
    have := (div_lt_iff₀ (sub_pos.mpr ht)).mp (h.trans_lt hneg)
    exact lt_max_of_lt_right (by linarith)
  · have h := (curve_convex (by decide : 0 < 42)).slope_mono_adjacent
      (x := l) lp (z := t) hp ha.1 ht
    have hpos : 0 < (curve 42 a - curve 42 l) / (a-l) :=
      div_pos (by linarith [bL]) (sub_pos.mpr ha.1)
    have := (lt_div_iff₀ (sub_pos.mpr ht)).mp (hpos.trans_le h)
    exact lt_max_of_lt_left (by linarith)

theorem crossing_of_six (h : Six) : ∃ a μ, Crossing a μ := by
  obtain ⟨hl,hr,he₁,he₂,hu₁,hu₂⟩ := h
  have hn : 0 < 42 := by decide
  have hm : 0 < 43 := by decide
  have hl' : curve 42 l < b := strict_curve_lt hn hl
  have hr' : curve 43 r < b := strict_curve_lt hm hr
  have hleft := @left_growth _ (curve_convex hm) hr' (exceeds_lt_curve hm he₂)
  have hright := @right_growth _ (curve_convex hn) hl' (exceeds_lt_curve hn he₁)
  have hc : envelope c < L + ε := max_lt (strict_curve_lt hn hu₁) (strict_curve_lt hm hu₂)
  have hstart : curve 42 l - curve 43 l < 0 := by
    linarith [bL, hleft lc.le lp, mul_nonneg dp.le (sub_nonneg.mpr lc.le)]
  have hstop : 0 < curve 42 r - curve 43 r := by
    linarith [bL, hright cr.le, mul_nonneg dp.le (sub_nonneg.mpr cr.le)]
  have cc : ContinuousOn (fun t => curve 42 t - curve 43 t) (Icc l r) :=
    ((curve_continuous hn).sub (curve_continuous hm)).mono fun _ ht => lp.trans_le ht.1
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (lc.trans cr).le cc
    (show (0:ℝ) ∈ Icc (curve 42 l - curve 43 l) (curve 42 r - curve 43 r)
      from ⟨hstart.le,hstop.le⟩)
  change curve 42 a - curve 43 a = 0 at he
  have hain : a ∈ Ioo l r := by
    refine ⟨ha.1.lt_of_ne ?_,ha.2.lt_of_ne ?_⟩
    · rintro rfl
      exact hstart.ne he
    · rintro rfl
      exact hstop.ne' he
  have ha0 := lp.trans hain.1
  have hgrow : L + d * |a-c| < curve 42 a := by
    rcases le_total a c with hle|hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      linarith [hleft hle ha0]
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hright hle
  have hlow : L < curve 42 a := by linarith [mul_nonneg dp.le (abs_nonneg (a-c))]
  have hu := strict_outside hain hl' hr' hlow rfl (sub_eq_zero.mp he).symm
  have hhi : curve 42 a < L + ε := by
    by_cases heq : c = a
    · rw [← heq]
      exact (le_max_left _ _).trans_lt hc
    exact (hu c (lp.trans lc) heq).trans hc
  refine ⟨a,curve 42 a,ha0,rfl,(sub_eq_zero.mp he).symm,hu,⟨hlow,hhi⟩,?_⟩
  have eps := show ε = d * (1 / 10^35) by norm_num [d,ε]
  exact lt_of_mul_lt_mul_left (by linarith : d * |a-c| < d * (1 / 10^35)) dp.le

end Pencil
end WeightedHilbert
