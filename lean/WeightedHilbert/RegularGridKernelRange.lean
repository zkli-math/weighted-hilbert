import Arithmetic.RegularGridData
import WeightedHilbert.RegularGridSaving
import WeightedHilbert.BoxReal

/-!
# Exact enclosure of the endpoint coefficients

Both kernels are decreasing up to argument 2. The signed derivative kernel
increases thereafter. Include its minimum when the argument interval crosses 2.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators
namespace WeightedHilbert.RegularGrid

open Stopping Regular

lemma contains_boxQ (q : ℚ) : (boxQ q).Contains (q : ℝ) := by
  rw [Rat.cast_def]
  simpa only [boxQ, Int.cast_natCast] using
    (Box.contains_rat q.num q.den (Int.natCast_pos.mpr q.den_pos))

lemma contains_between {X : Box} {a b x : ℝ} (ha : X.Contains a) (hb : X.Contains b)
    (hl : a ≤ x) (hr : x ≤ b) : X.Contains x := ⟨ha.1.trans hl,hr.trans hb.2⟩

lemma contains_spanQ {l r : ℚ} {x : ℝ} (hx : x ∈ Icc (l:ℝ) r) :
    (spanQ l r).Contains x := contains_between ((contains_boxQ l).hull_left _)
      ((contains_boxQ r).hull_right _) hx.1 hx.2

@[simp] lemma cast_pointQ (k : ℕ) : (pointQ k : ℝ) = RegularMoment.point k := by
  unfold pointQ RegularMoment.point
  push_cast
  rfl

@[simp] lemma cast_kerQ (der : Bool) (q : ℚ) : (kerQ der q : ℝ) = kernel der q := by
  cases der <;> simp [kerQ, kernel, fKer, gKer]

@[simp] lemma cast_errorQ (der : Bool) (d Y a b : ℚ) :
    (errorQ der d Y a b : ℝ) = cellError der d Y a b := by
  cases der <;> simp [errorQ, cellError, curvature, abs_eq_max_neg]

lemma kernel_anti (der : Bool) {a b : ℝ} (ha : -(1/2) ≤ a) (h : a ≤ b)
    (hb : der = true → b ≤ 2) : kernel der b ≤ kernel der a := by
  have hd (z : ℝ) (hz : z ∈ Icc a b) := kernel_D der (z := z) (by linarith [hz.1])
  have ht : AntitoneOn (kernel der) (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (f' := kerD der) (fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt)
    intro z hz
    have hz' := interior_subset hz
    have hp : 0 < 1+z := by linarith [hz'.1]
    cases der
    · exact div_nonpos_of_nonpos_of_nonneg (by norm_num : (-2:ℝ) ≤ 0) (pow_nonneg hp.le 3)
    · exact div_nonpos_of_nonpos_of_nonneg
        (by linarith [hz'.2,hb rfl] : 2*(z-2) ≤ 0) (pow_nonneg hp.le 4)
  exact ht (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

lemma kernel_mono {a b : ℝ} (ha : 2 ≤ a) (h : a ≤ b) :
    kernel true a ≤ kernel true b := by
  have hd (z : ℝ) (hz : z ∈ Icc a b) := kernel_D true (z := z) (by linarith [hz.1])
  have ht : MonotoneOn (kernel true) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (f' := kerD true) (fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt)
    intro z hz
    have hz' := interior_subset hz
    exact div_nonneg (by linarith [hz'.1] : 0 ≤ 2*(z-2)) (by positivity : 0 ≤ (1+z)^4)
  exact ht (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

lemma contains_rangeKer (der : Bool) {l r : ℚ} (hl : -(1/2) ≤ (l:ℝ)) {z : ℝ}
    (hz : z ∈ Icc (l:ℝ) r) : (rangeKer der l r).Contains (kernel der z) := by
  let u := spanQ (kerQ der l) (kerQ der r)
  have ha : u.Contains (kernel der l) := by
    rw [← cast_kerQ]; exact (contains_boxQ _).hull_left _
  have hb : u.Contains (kernel der r) := by
    rw [← cast_kerQ]; exact (contains_boxQ _).hull_right _
  rw [rangeKer]
  split_ifs with h
  · rcases h with ⟨rfl,hl',hr'⟩
    have hm : (boxQ (kerQ true 2)).Contains (kernel true 2) := by
      simpa only [cast_kerQ, Rat.cast_ofNat] using contains_boxQ (kerQ true 2)
    rcases le_total z 2 with h|h
    · exact contains_between (hm.hull_right _) (ha.hull_left _)
        (kernel_anti _ (hl.trans hz.1) h (fun _ => le_rfl)) (kernel_anti _ hl hz.1 (fun _ => h))
    · exact contains_between (hm.hull_right _) (hb.hull_left _)
        (kernel_mono le_rfl h) (kernel_mono h hz.2)
  · by_cases hh : der = true ∧ (2:ℝ) ≤ l
    · rcases hh with ⟨rfl,h2⟩
      exact contains_between ha hb (kernel_mono h2 hz.1) (kernel_mono (h2.trans hz.1) hz.2)
    have hr : der = true → (r:ℝ) ≤ 2 := by
      intro hd
      have hh' : (l:ℝ) < 2 := lt_of_not_ge fun h' => hh ⟨hd,h'⟩
      by_contra! h'
      exact h ⟨hd,by exact_mod_cast hh'.le,by exact_mod_cast h'.le⟩
    exact contains_between hb ha (kernel_anti _ (hl.trans hz.1) hz.2 hr)
      (kernel_anti _ hl hz.1 (fun h' => hz.2.trans (hr h')))

end WeightedHilbert.RegularGrid
