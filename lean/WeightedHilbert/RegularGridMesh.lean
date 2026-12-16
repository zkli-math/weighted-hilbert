import WeightedHilbert.RegularGridIntegral
import Arithmetic.RegularGridSweepData

/-!
# Coverage by the parameter rectangles

Each successor window is checked by its extreme endpoints. Adjacent cells
have matching endpoints, including the cell beginning at 1/200.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators
namespace WeightedHilbert.RegularGrid

open Stopping Regular

variable {Y : Array Cell} {k f e : ℕ} {y : ℝ}

structure CellSpec (Y : Array Cell) (k : ℕ) (a : Cell) : Prop where
  zero : 0 ≤ a.l
  width : a.l < a.r
  one : a.r ≤ 1
  split : a.r ≤ 1/200 ∨ 1/200 ≤ a.l
  adjacent : k+1 = Y.size ∨ a.r = Y[k+1]!.l
  order : a.first ≤ a.last
  bound : a.last < Y.size
  lower : Y[a.first]!.l ≤ argQ a.l
  upper : argQ a.r ≤ Y[a.last]!.r

structure MeshSpec (Y : Array Cell) : Prop where
  pos : 0 < Y.size
  left : Y[0]!.l = 0
  right : Y[Y.size-1]!.r = 1
  cells : ∀ k < Y.size, CellSpec Y k Y[k]!

lemma mesh_spec (ho : meshOK Y = true) : MeshSpec Y := by
  simp only [meshOK, Bool.and_eq_true, decide_eq_true_eq] at ho
  obtain ⟨⟨h,h0,h1⟩,hc⟩ := ho
  refine ⟨h,h0,h1,?_⟩
  intro k hk
  have ht := all_range hc k hk
  simp only [cellOK, decide_eq_true_eq] at ht
  exact ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1,ht.2.2.2.2.1,ht.2.2.2.2.2.1,
    ht.2.2.2.2.2.2.1,ht.2.2.2.2.2.2.2.1,ht.2.2.2.2.2.2.2.2⟩

lemma MeshSpec.right_open (h : MeshSpec Y) (hfe : f ≤ e) (he : e < Y.size)
    (hl : (Y[f]!.l:ℝ) ≤ y) (hr : y < Y[e]!.r) :
    ∃ t, f ≤ t ∧ t ≤ e ∧ y ∈ Ico (Y[t]!.l:ℝ) Y[t]!.r := by
  induction e, hfe using Nat.le_induction with
  | base => exact ⟨_,le_rfl,le_rfl,hl,hr⟩
  | succ e hfe ih =>
    by_cases hh : y < (Y[e]!.r:ℝ)
    · obtain ⟨t,ht,ht',hy⟩ := ih (by omega) hh
      exact ⟨t,ht,ht'.trans (Nat.le_succ _),hy⟩
    · have ha := (h.cells e (by omega)).adjacent.resolve_left (by omega)
      refine ⟨e+1,by omega,le_rfl,?_,hr⟩
      rw [← ha]
      exact le_of_not_gt hh

lemma MeshSpec.closed (h : MeshSpec Y) (hfe : f ≤ e) (he : e < Y.size)
    (hl : (Y[f]!.l:ℝ) ≤ y) (hr : y ≤ Y[e]!.r) :
    ∃ t, f ≤ t ∧ t ≤ e ∧ y ∈ Icc (Y[t]!.l:ℝ) Y[t]!.r := by
  rcases hr.eq_or_lt with hr|hr
  · refine ⟨e,hfe,le_rfl,?_,hr.le⟩
    rw [hr]
    exact Rat.cast_le.mpr (h.cells e he).width.le
  obtain ⟨t,ht,ht',hy⟩ := h.right_open hfe he hl hr
  exact ⟨t,ht,ht',hy.1,hy.2.le⟩

lemma MeshSpec.cover (h : MeshSpec Y) (hy : y ∈ Ico (0:ℝ) 1) :
    ∃ t < Y.size, y ∈ Ico (Y[t]!.l:ℝ) Y[t]!.r := by
  have ht : Y.size-1 < Y.size := Nat.sub_lt h.pos Nat.one_pos
  obtain ⟨t,_,he,hx⟩ := h.right_open (y := y) (Nat.zero_le _) ht
    (by rw [h.left, Rat.cast_zero]; exact hy.1) (by rw [h.right, Rat.cast_one]; exact hy.2)
  exact ⟨t, he.trans_lt ht,hx⟩

lemma MeshSpec.broad (h : MeshSpec Y) (hy : y ∈ Icc (1/200:ℝ) 1) :
    ∃ t < Y.size, 1/200 ≤ Y[t]!.l ∧ y ∈ Icc (Y[t]!.l:ℝ) Y[t]!.r := by
  rcases hy.2.eq_or_lt with he|he
  · have ht : Y.size-1 < Y.size := Nat.sub_lt h.pos Nat.one_pos
    have hc := h.cells _ ht
    refine ⟨Y.size-1,ht,hc.split.resolve_left ?_,?_⟩
    · rw [h.right]
      norm_num
    rw [he, h.right, Rat.cast_one]
    exact right_mem_Icc.mpr (by simpa [h.right] using (Rat.cast_le (K := ℝ)).mpr hc.width.le)
  obtain ⟨t,ht,hx⟩ := h.cover ⟨(by norm_num : (0:ℝ) ≤ 1/200).trans hy.1,he⟩
  refine ⟨t,ht,(h.cells _ ht).split.resolve_left ?_,hx.1,hx.2.le⟩
  intro hh
  have hh' : (Y[t]!.r:ℝ) ≤ 1/200 := by simpa using (Rat.cast_le (K := ℝ)).mpr hh
  exact (not_lt_of_ge (hh'.trans hy.1)) hx.2

def meshEnds (Y : Array Cell) : Finset ℝ :=
  ((Finset.range Y.size).image (fun k => (Y[k]!.l:ℝ))) ∪
    (Finset.range Y.size).image (fun k => (Y[k]!.r:ℝ))

lemma interior_of_outside {k : ℕ} (hk : k < Y.size) (hn : y ∉ meshEnds Y)
    (hy : y ∈ Icc (Y[k]!.l:ℝ) Y[k]!.r) : y ∈ Ioo (Y[k]!.l:ℝ) Y[k]!.r := by
  constructor
  · exact lt_of_le_of_ne hy.1 (fun h => hn (Finset.mem_union.mpr
      (.inl (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,h⟩))))
  · exact lt_of_le_of_ne hy.2 (fun h => hn (Finset.mem_union.mpr
      (.inr (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,h.symm⟩))))

lemma next_monotone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : nextArg x ≤ nextArg y := by
  rcases hxy.eq_or_lt with rfl|h
  · exact le_rfl
  exact (next_mono hx h).le

@[simp] lemma cast_argQ (x : ℚ) : (argQ x : ℝ) = nextArg x := by
  simp [argQ, nextArg]

lemma MeshSpec.successor (h : MeshSpec Y) {a : Cell} (hc : CellSpec Y k a)
    (hy : y ∈ Icc (a.l:ℝ) a.r) :
    ∃ t, a.first ≤ t ∧ t ≤ a.last ∧ nextArg y ∈ Icc (Y[t]!.l:ℝ) Y[t]!.r := by
  have hl := (Rat.cast_le (K := ℝ)).mpr hc.lower
  have hr := (Rat.cast_le (K := ℝ)).mpr hc.upper
  rw [cast_argQ] at hl hr
  have h0 : 0 ≤ (a.l:ℝ) := Rat.cast_nonneg.mpr hc.zero
  exact h.closed hc.order hc.bound (hl.trans (next_monotone h0 hy.1))
    ((next_monotone (h0.trans hy.1) hy.2).trans hr)

end WeightedHilbert.RegularGrid
