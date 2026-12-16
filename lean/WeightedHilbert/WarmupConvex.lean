import WeightedHilbert.WarmupKernels

/-!
# Chord bounds for the step integrals

On a parameter interval that does not cross a cutoff, each backward
integral uses a single formula. The reciprocal chord remainder proves
convexity of both the complete and the truncated expressions.
-/

noncomputable section
open Set
namespace WeightedHilbert.Warmup

variable {α β l r a b x : ℝ}

lemma inv_gap (hs : α + β = 1)
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (he : x = α*a + β*b) :
    α * (1/a) + β * (1/b) - 1/x = α * β * (a - b)^2 / (a * b * x) := by
  field_simp
  rw [he, show α = 1-β by linarith]
  ring

lemma inv_chord (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : α + β = 1)
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (he : x = α*a + β*b) :
    1/x ≤ α * (1/a) + β * (1/b) := by
  rw [← sub_nonneg, inv_gap hs ha hb hx he]
  positivity

lemma prod_chord {c d z : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : α + β = 1)
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (he : x = α*a + β*b)
    (hc : 0 < c) (hd : 0 < d) (hz : 0 < z) (hf : z = α*c + β*d)
    (hm : 0 ≤ (a-b)*(c-d)) :
    1/(x*z) ≤ α * (1/(a*c)) + β * (1/(b*d)) := by
  have hg : α * (1/(a*c)) + β * (1/(b*d)) -
      (α * (1/a) + β * (1/b)) * (α * (1/c) + β * (1/d)) =
      α * β * ((a-b) * (c-d)) / (a*b*c*d) := by
    field_simp
    rw [show α = 1-β by linarith]
    ring
  rw [← one_div_mul_one_div]
  refine (mul_le_mul (inv_chord hα hβ hs ha hb hx he) (inv_chord hα hβ hs hc hd hz hf)
    (by positivity) (by positivity)).trans ?_
  rw [← sub_nonneg, hg]
  positivity

lemma whole_chord (hl : 0 < l) (hlr : l ≤ r)
    (ha : 0 < 1+a*l) (ha' : 0 < 1+a*r)
    (hb : 0 < 1+b*l) (hb' : 0 < 1+b*r)
    (hx : 0 < 1+x*l) (hx' : 0 < 1+x*r)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : α+β = 1) (he : x = α*a+β*b) :
    whole l r x ≤ α * whole l r a + β * whole l r b := by
  have hc (s : ℝ) : 1+x*s = α*(1+a*s)+β*(1+b*s) := by
    rw [he]
    linear_combination -hs
  have hd : 0 ≤ (1+a*l-(1+b*l)) * (1+a*r-(1+b*r)) := by
    rw [show (1+a*l-(1+b*l)) * (1+a*r-(1+b*r)) = (a-b)^2*l*r by ring]
    have hr := hl.trans_le hlr
    positivity
  have h := prod_chord hα hβ hs ha hb hx (hc l) ha' hb' hx' (hc r) hd
  convert mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hlr) using 1 <;> unfold whole <;> ring

lemma partial_chord (hl : 0 < l)
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (ha' : 2*a*l ≤ 1) (hb' : 2*b*l ≤ 1) (hx' : 2*x*l ≤ 1)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : α+β = 1) (he : x = α*a+β*b) :
    partialStep l x ≤ α * partialStep l a + β * partialStep l b := by
  have hA : 0 < 1-a*l := by linarith
  have hB : 0 < 1-b*l := by linarith
  have hX : 0 < 1-x*l := by linarith
  have h₁ := inv_gap hs ha hb hx he
  have h₂ := inv_gap hs hA hB hX (by rw [he]; linear_combination -hs)
  have hden : (a * b * x) * l^3 ≤ (1-a*l)*(1-b*l)*(1-x*l) := by
    rw [show a*b*x*l^3 = (a*l)*(b*l)*(x*l) by ring]
    exact mul_le_mul (mul_le_mul (by linarith) (by linarith) (by positivity) hA.le)
      (by linarith) (by positivity) (mul_pos hA hB).le
  have h₃ : l * (α * β * (1 - a*l - (1 - b*l))^2 / ((1-a*l)*(1-b*l)*(1-x*l))) ≤
      α * β * (a-b)^2 / (a*b*x) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ α*β*(a-b)^2)
      using 1
    ring
  unfold partialStep
  rw [← h₁, ← h₂] at h₃
  simp only [div_eq_mul_inv] at h₃ ⊢
  linarith only [h₃]

lemma backward_cut (hr : 1 ≤ 2*x*r) (hl : 2*x*l ≤ 1) (hx : 0 < x) :
    backwardStep l r x = partialStep l x := by
  unfold backwardStep
  split_ifs with h
  · have h' : r = 1 / (2*x) := (eq_div_iff (by positivity)).mpr
      (by rw [mul_comm]; exact h.antisymm hr)
    rw [h', whole_at_cut hx hl]
  · rfl

lemma backward_empty (hl : 1 ≤ 2*x*l) (hlr : l ≤ r) (hx : 0 < x) :
    backwardStep l r x = 0 := by
  have hr := hl.trans (mul_le_mul_of_nonneg_left hlr (by positivity))
  by_cases h : 2*x*l ≤ 1
  · rw [backward_cut hr h hx, partialStep, sub_eq_zero,
      div_eq_div_iff hx.ne' (by linarith : 1-x*l ≠ 0)]
    linarith
  · have h' : ¬ 2*x*r ≤ 1 := fun hh =>
      h ((mul_le_mul_of_nonneg_left hlr (by positivity : 0 ≤ 2*x)).trans hh)
    rw [backwardStep, if_neg h', if_neg h]

/-- A step is entirely present, cut throughout, or absent throughout a grid piece. -/
def NoCrossing (l r a b : ℝ) : Prop :=
  2*b*r ≤ 1 ∨ (1 ≤ 2*a*r ∧ 2*b*l ≤ 1) ∨ 1 ≤ 2*a*l

lemma backward_chord (hl : 0 < l) (hlr : l ≤ r)
    (ha : 0 ≤ a) (hx : x ∈ Icc a b) (hn : NoCrossing l r a b)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : α+β = 1) (he : x = α*a+β*b) :
    backwardStep l r x ≤ α * backwardStep l r a + β * backwardStep l r b := by
  have hp := hl.trans_le hlr
  have hb := ha.trans (hx.1.trans hx.2)
  have hx0 := ha.trans hx.1
  have lo (v : ℝ) (hv : 0 ≤ v) : 2*a*v ≤ 2*x*v :=
    mul_le_mul_of_nonneg_right (by linarith [hx.1]) hv
  have hi (v : ℝ) (hv : 0 ≤ v) : 2*x*v ≤ 2*b*v :=
    mul_le_mul_of_nonneg_right (by linarith [hx.2]) hv
  rcases hn with h | ⟨h,h'⟩ | h
  · have h₁ := (hi r hp.le).trans h
    have h₂ := (lo r hp.le).trans h₁
    rw [backwardStep, backwardStep, backwardStep, if_pos h₁, if_pos h₂, if_pos h]
    have h₃ (y : ℝ) (hy : 0 ≤ y) (hr : 2*y*r ≤ 1) :
        0 < 1 + -y*l ∧ 0 < 1 + -y*r := by
      have h₄ := mul_le_mul_of_nonneg_left hlr hy
      constructor <;> linarith
    exact whole_chord hl hlr (h₃ a ha h₂).1 (h₃ a ha h₂).2
      (h₃ b hb h).1 (h₃ b hb h).2 (h₃ x hx0 h₁).1 (h₃ x hx0 h₁).2 hα hβ hs
      (by rw [he]; ring)
  · have ha' : 0 < a := lt_of_le_of_ne ha fun h₀ => by rw [← h₀] at h; norm_num at h
    have hx' := ha'.trans_le hx.1
    have hb' := hx'.trans_le hx.2
    have h₁ := (hi l hl.le).trans h'
    have h₂ := (lo l hl.le).trans h₁
    have h₃ := h.trans (lo r hp.le)
    have h₄ := h₃.trans (hi r hp.le)
    rw [backward_cut h₃ h₁ hx', backward_cut h h₂ ha', backward_cut h₄ h' hb']
    exact partial_chord hl ha' hb' hx' h₂ h' h₁ hα hβ hs he
  · have ha' : 0 < a := lt_of_le_of_ne ha fun h₀ => by rw [← h₀] at h; norm_num at h
    have hx' := ha'.trans_le hx.1
    have hb' := hx'.trans_le hx.2
    have h₁ := h.trans (lo l hl.le)
    have h₂ := h₁.trans (hi l hl.le)
    rw [backward_empty h₁ hlr hx', backward_empty h hlr ha', backward_empty h₂ hlr hb']
    simp

lemma step_chord (hl : 0 < l) (hlr : l ≤ r)
    (ha : 0 ≤ a) (hx : x ∈ Icc a b) (hn : NoCrossing l r a b)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : α+β = 1) (he : x = α*a+β*b) :
    step l r x ≤ α * step l r a + β * step l r b := by
  have hp := hl.trans_le hlr
  have hb := ha.trans (hx.1.trans hx.2)
  have hx0 := ha.trans hx.1
  have hw := whole_chord hl hlr (a := a) (b := b) (x := x)
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) hα hβ hs he
  have ht := backward_chord hl hlr ha hx hn hα hβ hs he
  unfold step
  linarith only [hw, ht]

end WeightedHilbert.Warmup
