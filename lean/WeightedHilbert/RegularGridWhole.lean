import WeightedHilbert.RegularGridRows

/-!
# Exact dot product enclosure for a whole cell

The signed forward kernel is shifted by one before multiplication. Both
the upper and the lower chord estimates are preserved by the shift.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators
namespace WeightedHilbert.RegularGrid

open Stopping Regular

open Box (Triple)
open RegularMoment (point point_nonneg point_lt left right)

variable {n k : ℕ} {m : Fin n → ℝ} {i : Fin n} {A : Triple}

lemma valid_z (hv : A.valid = true) :
    0 ≤ A.z.lo ∧ A.z.lo ≤ A.z.hi := by
  simp only [Triple.valid, Bool.and_eq_true, Box.good, decide_eq_true_eq] at hv
  exact hv.2

lemma contains_lo {b : Box} (hb : b.lo ≤ b.hi) : b.Contains (Box.val b.lo) :=
  ⟨le_rfl, Box.val_le_val.mpr hb⟩

lemma contains_hi {b : Box} (hb : b.lo ≤ b.hi) : b.Contains (Box.val b.hi) :=
  ⟨Box.val_le_val.mpr hb, le_rfl⟩

lemma zero_factor {b : Box} (hb : b.lo ≤ b.hi) : ((0:Box) * b).Contains 0 := by
  have h := Box.contains_zero.mul (contains_lo (b := b) hb)
  exact (congrArg ((0:Box)*b).Contains (zero_mul (Box.val b.lo))).mp h

lemma two_factor (hv : A.valid = true) (hA : Moment m i k A)
    {X Y : Box} {x y : ℝ} (hx : X.Contains x) (hy : Y.Contains y) :
    (pairValue ⟨X,Y,0⟩ A).Contains
      (x * left m i (point k) (point (k+1)) + y * right m i (point k) (point (k+1))) := by
  have h := ((hx.mul hA.lo).add (hy.mul hA.hi)).add (zero_factor (valid_z hv).2)
  rw [add_zero] at h
  exact h

lemma uniform_pair (hv : A.valid = true) (hA : Moment m i k A)
    {X : Box} {x : ℝ} (hx : X.Contains x) :
    (pairValue ⟨X,X,0⟩ A).Contains (x * momentCell m i k) := by
  rw [momentCell, mul_add]
  exact two_factor hv hA hx hx

lemma endpoint_bound (der : Bool) {L H : ℚ} {c : ℝ} (hc : c ∈ Icc (L:ℝ) H)
    (k : ℕ) (hl : -(1/2) ≤ (L:ℝ)*point k) :
    (rangeKer der (L*pointQ k) (H*pointQ k)).Contains (kernel der (c*point k)) := by
  apply contains_rangeKer
  · simpa only [Rat.cast_mul, cast_pointQ] using hl
  simp only [Rat.cast_mul, cast_pointQ, mem_Icc]
  exact ⟨mul_le_mul_of_nonneg_right hc.1 (point_nonneg _),
    mul_le_mul_of_nonneg_right hc.2 (point_nonneg _)⟩

lemma chord_pair (hm : ∀ i, 0 < m i) (hi : IntegrableOn (K m i) (Ioi 0))
    (hk : k < 608) (hv : A.valid = true) (hA : Moment m i k A) (der : Bool)
    {B : Box} {u : ℝ} (hu : B.Contains u) {L H d Y : ℚ} {c : ℝ}
    (hc : c ∈ Icc (L:ℝ) H) (hd : -(1/2) ≤ (d:ℝ)) (hY : |c| ≤ Y)
    (hL : ∀ t ∈ Icc (point k) (point (k+1)), (d:ℝ) ≤ (L:ℝ)*t) :
    (pairValue (chordVec der B L H (pointQ k) (pointQ (k+1)) d Y) A).Contains
      (cellSum der (K m i) c (point k) (point (k+1)) + u * momentCell m i k) := by
  have ha := point_nonneg k
  have hab := point_lt hk
  have hx := endpoint_bound der hc k (hd.trans (hL _ (left_mem_Icc.mpr hab.le)))
  have hy := endpoint_bound der hc (k+1) (hd.trans (hL _ (right_mem_Icc.mpr hab.le)))
  have he := contains_boxQ (errorQ der d Y (pointQ k) (pointQ (k+1)))
  rw [cast_errorQ, cast_pointQ, cast_pointQ] at he
  have he' := he.err_of_abs (le_of_eq (abs_neg _))
  have h1 := two_factor hv hA ((hx.add he').add hu) ((hy.add he').add hu)
  have h2 := two_factor hv hA ((hx.add he.err).add hu) ((hy.add he.err).add hu)
  have hh := full_bounds hm hi der ha hab hd hY (fun t ht => (hL t ht).trans
    (mul_le_mul_of_nonneg_right hc.1 (ha.trans ht.1)))
  apply contains_between h1 h2
  · unfold momentCell
    linarith only [hh.1]
  · unfold momentCell
    linarith only [hh.2]

lemma outward_pair (hm : ∀ i, 0 < m i) (hi : IntegrableOn (K m i) (Ioi 0))
    (hk : k < 608) (hv : A.valid = true) (hA : Moment m i k A) (der : Bool)
    {l r : ℚ} (hl : 0 ≤ l) {y : ℝ} (hy : y ∈ Icc (l:ℝ) r) :
    (pairValue (outwardVec der l r k) A).Contains
      (whole der m i y k + (if der then 1 else 0) * momentCell m i k) := by
  have h0 : 0 ≤ (l:ℝ) := Rat.cast_nonneg.mpr hl
  have hu : (if der then 1 else 0 : Box).Contains (if der then 1 else 0) := by
    split_ifs
    · exact Box.contains_one
    · exact Box.contains_zero
  apply chord_pair hm hi hk hv hA der hu hy
  · rw [Rat.cast_mul, cast_pointQ]
    exact (by norm_num : -(1/2:ℝ) ≤ 0).trans (mul_nonneg h0 (point_nonneg _))
  · rw [abs_of_nonneg (h0.trans hy.1)]
    exact hy.2
  intro t ht
  rw [Rat.cast_mul, cast_pointQ]
  exact mul_le_mul_of_nonneg_left ht.1 h0

lemma inward_whole_pair (hm : ∀ i, 0 < m i) (hi : IntegrableOn (K m i) (Ioi 0))
    (hk : k < 608) (hv : A.valid = true) (hA : Moment m i k A) (der : Bool)
    {l r : ℚ} {y : ℝ} (hy : 0 < y) (hyr : y ∈ Icc (l:ℝ) r)
    (hb : r*pointQ (k+1) ≤ 1/2) :
    (pairValue (inwardVec der l r k) A).Contains (inward der m i y k) := by
  have hr : (r:ℝ)*point (k+1) ≤ 1/2 := by
    simpa only [Rat.cast_mul, cast_pointQ, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hb
  have hh : -y ∈ Icc ((-r:ℚ):ℝ) ((-l:ℚ):ℝ) := by
    simpa only [Rat.cast_neg, mem_Icc, neg_le_neg_iff] using And.intro hyr.2 hyr.1
  rw [inwardVec, inward, cut_whole der _ (point_nonneg _) hy
    ((mul_le_mul_of_nonneg_right hyr.2 (point_nonneg _)).trans hr)]
  simp only [if_pos hb]
  have hc := chord_pair hm hi hk hv hA der Box.contains_zero hh
    (d := -r*pointQ (k+1)) (Y := r)
    (by rw [Rat.cast_mul, Rat.cast_neg, cast_pointQ, neg_mul]; exact neg_le_neg hr)
    (by rw [abs_neg, abs_of_pos hy]; exact hyr.2) (by
      intro t ht
      rw [Rat.cast_mul, Rat.cast_neg, cast_pointQ]
      exact mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr (hy.le.trans hyr.2)))
  rwa [zero_mul, add_zero] at hc

end WeightedHilbert.RegularGrid
