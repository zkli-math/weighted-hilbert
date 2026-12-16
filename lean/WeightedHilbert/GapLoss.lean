import WeightedHilbert.InteriorBound
import WeightedHilbert.RegularChangesGap

/-!
# A quantitative loss for a gap between similar spacings

In a regular string the two ratios only have to belong to [15/16,1].
Use as much of this freedom as possible before shortening a gap.
No extra computational comparisons are required.
-/
noncomputable section
open Set
namespace WeightedHilbert.Gap

open Stopping Strings

variable {n : ℕ} {x b : Fin n → ℝ} {i j : Fin n} {r l : Fin n → Ray}

def Similar (s t : ℝ) := η * max s t < min s t

def loss (s t d : ℝ) : ℝ :=
  if η * max s t < min s t then min (1/16) (1 - min s t / d) else 0

def right (x b : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.val+1 < n then
    let j : Fin n := ⟨i.val+1,h⟩
    loss (b i) (b j) (x j-x i)
  else 0

def left (x b : Fin n → ℝ) (j : Fin n) : ℝ :=
  if h : 0 < j.val then
    let i : Fin n := ⟨j.val-1,by omega⟩
    loss (b i) (b j) (x j-x i)
  else 0

/-- Sum over the two directions at every site, equivalently a sum of
the loss on each consecutive pair times the sum of its two weights. -/
def total (x b : Fin n → ℝ) (u : Fin n → ℂ) : ℝ :=
  ∑ i, (right x b i + left x b i) * (mass u i / b i)

theorem right_end (hi : i.val+1 = n) : right x b i = 0 := by simp [right,hi]
theorem left_end (hj : j.val = 0) : left x b j = 0 := by simp [left,hj]

theorem right_eq (h : i.val+1 = j.val) :
    right x b i = loss (b i) (b j) (x j-x i) := by
  have hs : i.val+1 < n := by omega
  rw [right,dif_pos hs]
  have e : (⟨i.val+1,hs⟩ : Fin n) = j := Fin.ext h
  simp only [e]

theorem left_eq (h : i.val+1 = j.val) :
    left x b j = loss (b i) (b j) (x j-x i) := by
  have hs : 0 < j.val := by omega
  rw [left,dif_pos hs]
  have e : (⟨j.val-1,by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  simp only [e]

theorem in_range (hx : StrictMono x) (hb : Admissible x b) (h : i.val+1 = j.val) :
    loss (b i) (b j) (x j-x i) ∈ Icc (0:ℝ) (1/16) := by
  have hlt : i < j := by omega
  have hle := (min_le_max : min (b i) (b j) ≤ max (b i) (b j)).trans
    (Compression.max_le_gap hx hb hlt)
  have h₁ := (div_le_one (sub_pos.mpr (hx hlt))).mpr hle
  unfold loss
  split
  · exact ⟨le_min (by norm_num) (sub_nonneg.mpr h₁),min_le_left _ _⟩
  · exact ⟨le_rfl,by norm_num⟩

theorem right_range (hx : StrictMono x) (hb : Admissible x b) (i : Fin n) :
    right x b i ∈ Icc (0:ℝ) (1/16) := by
  by_cases h : i.val+1 < n
  · let j : Fin n := ⟨i.val+1,h⟩
    rw [right_eq (j := j) rfl]
    exact in_range hx hb rfl
  · rw [right_end (by omega)]
    exact ⟨le_rfl,by norm_num⟩

theorem left_range (hx : StrictMono x) (hb : Admissible x b) (j : Fin n) :
    left x b j ∈ Icc (0:ℝ) (1/16) := by
  by_cases h : 0 < j.val
  · let i : Fin n := ⟨j.val-1,by omega⟩
    have h' : i.val+1 = j.val := by dsimp [i]; omega
    rw [left_eq h']
    exact in_range hx hb h'
  · rw [left_end (by omega)]
    exact ⟨le_rfl,by norm_num⟩

theorem total_nonneg (hx : StrictMono x) (hb : Admissible x b) (u : Fin n → ℂ) :
    0 ≤ total x b u :=
  Finset.sum_nonneg fun i _ => mul_nonneg
    (add_nonneg (right_range hx hb i).1 (left_range hx hb i).1)
    (div_nonneg (mass_nonneg _ _) (hb.pos _).le)

/-- Partially shorten a gap only if at least one end can use the higher
allowance. The labels, and hence the assignment, were fixed in advance. -/
def adjust (s t d : ℝ) : ℝ := min d (min s t / η)

theorem adjust_range {s t d : ℝ} (h : Similar s t) (hd : max s t ≤ d) :
    max s t ≤ adjust s t d ∧ adjust s t d ≤ d := by
  have hη : 0 < η := by norm_num [η]
  exact ⟨le_min hd ((le_div_iff₀ hη).mpr (by rw [mul_comm]; exact le_of_lt h)), min_le_left _ _⟩

theorem adjust_ratio {s t d : ℝ} (h : Similar s t) (hs : 0 < s) (ht : 0 < t)
    (hd : max s t ≤ d) :
    s / adjust s t d ∈ Icc η 1 ∧ t / adjust s t d ∈ Icc η 1 ∧
    loss s t d = 1 - min (s / adjust s t d) (t / adjust s t d) := by
  have hη : 0 < η := by norm_num [η]
  have hG := (adjust_range h hd).1
  have hpos := hs.trans_le ((le_max_left _ _).trans hG)
  have hlo : η * adjust s t d ≤ min s t := by
    rw [mul_comm]; exact (le_div_iff₀ hη).mp (min_le_right _ _)
  refine ⟨⟨(le_div_iff₀ hpos).mpr (hlo.trans (min_le_left _ _)),
    (div_le_one hpos).mpr ((le_max_left _ _).trans hG)⟩,
    ⟨(le_div_iff₀ hpos).mpr (hlo.trans (min_le_right _ _)),
    (div_le_one hpos).mpr ((le_max_right _ _).trans hG)⟩,?_⟩
  have hd' : 0 < d := hs.trans_le ((le_max_left _ _).trans hd)
  unfold Similar at h
  rw [loss,if_pos h,min_div_div_right hpos.le]
  rcases le_total d (min s t / η) with h₁|h₁
  · have h₂ : η ≤ min s t / d := by
      rw [le_div_iff₀ hd',mul_comm]; exact (le_div_iff₀ hη).mp h₁
    rw [adjust,min_eq_left h₁,min_eq_right (by unfold η at h₂; linarith)]
  · have h₂ : min s t / d ≤ η := by
      rw [div_le_iff₀ hd',mul_comm]; exact (div_le_iff₀ hη).mp h₁
    have hm : 0 < min s t := lt_min hs ht
    rw [adjust,min_eq_right h₁,min_eq_left (by unfold η at h₂; linarith)]
    unfold η
    field_simp
    ring

end WeightedHilbert.Gap
