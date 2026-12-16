import WeightedHilbert.Crossing

/-!
# Allowing the two costs to vary

The two finite comparisons are strict. Thus the same parameter
box works throughout a neighborhood of the crossing. Use the
corresponding value of the curve at each active length and a
common smaller rational number elsewhere.
-/
noncomputable section
open Filter Set Topology
namespace WeightedHilbert

def tabLevel : ℝ := 31581133/10000000

def regularLevel (n : ℕ) (t : ℝ) : ℝ :=
  if n = 42 ∨ n = 43 then curve n t else tabLevel

def centerLevel (n : ℕ) : ℝ :=
  if n = 42 ∨ n = 43 then Pencil.L else tabLevel

structure TestPoint (t : ℝ) : Prop where
  pos : 0 < t
  location : |t - Pencil.c| < 1/10^35
  digits : ∀ n, n = 42 ∨ n = 43 → Pencil.L < curve n t ∧ curve n t < Pencil.L + Pencil.ε

variable {a μ t : ℝ}

theorem small_level : tabLevel < Pencil.L := by norm_num [tabLevel,Pencil.L]

theorem Crossing.tab_lt (h : Crossing a μ) : tabLevel < μ :=
  small_level.trans h.digits.1

theorem Crossing.test (h : Crossing a μ) : TestPoint a := by
  refine ⟨h.pos,h.location,?_⟩
  rintro n (rfl|rfl)
  · rw [h.left]; exact h.digits
  · rw [h.right]; exact h.digits

theorem TestPoint.near (h : TestPoint a) : ∀ᶠ t in 𝓝 a, TestPoint t := by
  have ht : ∀ᶠ t in 𝓝 a, 0 < t := lt_mem_nhds h.pos
  have hl : ∀ᶠ t in 𝓝 a, |t-Pencil.c| < 1/10^35 :=
    (continuousAt_id.sub continuousAt_const).abs.eventually (gt_mem_nhds h.location)
  have hc (n : ℕ) (hn : n = 42 ∨ n = 43) :
      ∀ᶠ t in 𝓝 a, curve n t ∈ Ioo Pencil.L (Pencil.L + Pencil.ε) :=
    ((curve_continuous (by omega : 0 < n)).continuousAt (Ioi_mem_nhds h.pos)).eventually
      (isOpen_Ioo.mem_nhds (h.digits n hn))
  filter_upwards [ht,hl,hc 42 (Or.inl rfl),hc 43 (Or.inr rfl)] with t hp he h₁ h₂
  refine ⟨hp,he,?_⟩
  rintro n (rfl|rfl)
  · exact h₁
  · exact h₂

theorem Crossing.near (h : Crossing a μ) : ∀ᶠ t in 𝓝 a, TestPoint t := h.test.near

theorem TestPoint.le_level (h : TestPoint t) (n : ℕ) : tabLevel ≤ regularLevel n t := by
  unfold regularLevel
  split
  · next hn => exact (small_level.trans (h.digits n hn).1).le
  · exact le_rfl

theorem TestPoint.le_envelope (h : TestPoint t) : tabLevel ≤ envelope t :=
  le_trans (small_level.trans (h.digits 42 (Or.inl rfl)).1).le (le_max_left _ _)

theorem TestPoint.level_le (h : TestPoint t) (n : ℕ) : regularLevel n t ≤ envelope t := by
  unfold regularLevel
  split
  · next hn =>
    rcases hn with rfl|rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact h.le_envelope

theorem TestPoint.error (h : TestPoint t) (n : ℕ) :
    |regularLevel n t - centerLevel n| ≤ Pencil.ε := by
  unfold regularLevel centerLevel
  split
  · next hn =>
    obtain ⟨ha,hb⟩ := h.digits n hn
    rw [abs_of_pos (sub_pos.mpr ha)]
    linarith only [hb]
  · norm_num [Pencil.ε]

end WeightedHilbert
