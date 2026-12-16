import WeightedHilbert.RegularGridWhole

/-!
# Exact dot product enclosure for a moving endpoint

A partially included cell is bounded by its included length times
the ranges of the kernel and the profile. Empty cells are exact zeroes.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators
namespace WeightedHilbert.RegularGrid

open Stopping Regular

open Box (Triple)
open RegularMoment (point point_nonneg point_lt)

variable {n k : ℕ} {m : Fin n → ℝ} {i : Fin n} {A : Triple}

lemma third_factor (hA : Moment m i k A) {X : Box} {x : ℝ}
    (hx : (X * A.z).Contains x) : (pairValue ⟨0,0,X⟩ A).Contains x := by
  have hh := ((zero_factor hA.lo.ordered).add (zero_factor hA.hi.ordered)).add hx
  exact (congrArg (pairValue ⟨0,0,X⟩ A).Contains
    (show (0:ℝ)+0+x = x by ring)).mp hh

lemma widthQ_cast {a b t : ℚ} (ht : 0 < t) :
    (widthQ a b t : ℝ) = width a b t := by
  simp [widthQ, if_neg ht.ne', width, edge]

lemma width_span {a b l r : ℚ} (hab : (a:ℝ) ≤ b) (hl : 0 ≤ l)
    {y : ℝ} (hy : 0 < y) (hyr : y ∈ Icc (l:ℝ) r) :
    (spanQ (widthQ a b r) (widthQ a b l)).Contains (width a b y) := by
  apply contains_spanQ
  constructor
  · rw [widthQ_cast (Rat.cast_pos.mp (hy.trans_le hyr.2))]
    exact width_anti _ _ hy hyr.2
  rcases hl.eq_or_lt with he|he
  · rw [← he, widthQ, if_pos rfl, Rat.cast_sub, width]
    exact max_le (sub_le_sub_right (min_le_left _ _) _) (sub_nonneg.mpr hab)
  rw [widthQ_cast he]
  exact width_anti _ _ (Rat.cast_pos.mpr he) hyr.1

lemma ker_back_nonneg (der : Bool) {z : ℝ} (hz : -(1/2) ≤ z) (hz' : z ≤ 0) :
    0 ≤ kernel der z := by
  cases der
  · exact fKer_nonneg z
  · have hp : 0 < 1+z := by linarith
    exact div_nonneg (by linarith : 0 ≤ 1-z) (pow_nonneg hp.le 3)

lemma partial_kernel (der : Bool) {a l : ℚ} (ha : 0 ≤ (a:ℝ)) {y : ℝ}
    (hy : 0 < y) (hl : (l:ℝ) ≤ y) {v : ℝ} (hv : (a:ℝ) < v) (he : v < edge y) :
    (rangeKer der (-(1/2)) (-l*a)).Contains (kernel der (-y*v)) := by
  apply contains_rangeKer
  · norm_num
  simp only [Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_mul,
    neg_mul, mem_Icc, neg_le_neg_iff]
  exact ⟨((edge_lt hy).mp he).le, mul_le_mul hl hv.le ha hy.le⟩

lemma range_positive (der : Bool) {a l : ℚ} (hl : l*a ≤ 1/2) :
    0 ≤ Box.val (rangeKer der (-(1/2)) (-l*a)).hi ∧
      (rangeKer der (-(1/2)) (-l*a)).lo ≤ (rangeKer der (-(1/2)) (-l*a)).hi := by
  have h : (rangeKer der (-(1/2)) (-l*a)).Contains (kernel der (-(1/2))) := by
    apply contains_rangeKer
    · norm_num
    simp only [Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_mul,
      neg_mul, mem_Icc, neg_le_neg_iff, le_refl, true_and]
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hl
  exact ⟨(ker_back_nonneg _ le_rfl (by norm_num)).trans h.2,h.ordered⟩

lemma partial_enclosure (hm : ∀ i, 0 < m i) (hi : IntegrableOn (K m i) (Ioi 0))
    (hv : A.valid = true) (hA : Moment m i k A) (der : Bool) {y : ℝ}
    (hy : 0 < y) (ha : 1/2 ≤ point k) {W X : Box}
    (hw : W.Contains (width (point k) (point (k+1)) y))
    (hx : 0 ≤ Box.val X.hi ∧ X.lo ≤ X.hi)
    (hX : ∀ v ∈ Ioo (point k) (point (k+1)), v < edge y → X.Contains (kernel der (-y*v))) :
    ((W * X) * A.z).Contains (inward der m i y k) := by
  have hz := valid_z hv
  have h1 := (hw.mul (contains_lo (b := X) hx.2)).mul (contains_lo (b := A.z) hz.2)
  have h2 := (hw.mul (contains_hi (b := X) hx.2)).mul (contains_hi (b := A.z) hz.2)
  have hh := cut_bracket hi der hy (point_nonneg k) (b := point (k+1))
    (lo := Box.val X.lo * Box.val A.z.lo) (hi' := Box.val X.hi * Box.val A.z.hi) (by
      intro v h he
      have hp := (point_nonneg _).trans_lt h.1
      have hk := ker_back_nonneg der (z := -y*v)
        (by rw [neg_mul]; exact neg_le_neg ((edge_lt hy).mp he).le)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy.le) hp.le)
      obtain ⟨hl,hu⟩ := hX _ h he
      obtain ⟨hl',hu'⟩ := hA.cut ha v h
      exact ⟨mul_le_mul hl hl' (Box.val_nonneg.mpr hz.1) hk,
        mul_le_mul hu hu' (K_pos hm _ hp).le hx.1⟩)
  exact contains_between h1 h2 ((mul_assoc _ _ _).le.trans hh.1)
    (hh.2.trans_eq (mul_assoc _ _ _).symm)

lemma inward_pair (hm : ∀ i, 0 < m i) (hi : IntegrableOn (K m i) (Ioi 0))
    (hk : k < 608) (hv : A.valid = true) (hA : Moment m i k A) (der : Bool)
    {l r : ℚ} (hl : 0 ≤ l) {y : ℝ} (hy : 0 < y) (hyr : y ∈ Icc (l:ℝ) r)
    (hcut : cutOK l r k = true) :
    (pairValue (inwardVec der l r k) A).Contains (inward der m i y k) := by
  by_cases hb : r*pointQ (k+1) ≤ 1/2
  · exact inward_whole_pair hm hi hk hv hA der hy hyr hb
  simp only [inwardVec, if_neg hb]
  by_cases ha : 1/2 ≤ l*pointQ k
  · rw [if_pos ha]
    apply third_factor hA
    have ht : (1:ℝ)/2 ≤ (l:ℝ)*point k := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_mul, cast_pointQ] using
        (Rat.cast_le (K := ℝ)).mpr ha
    have hh := ht.trans (mul_le_mul_of_nonneg_right hyr.1 (point_nonneg _))
    rw [inward, cut_empty der _ (point_nonneg _) hy hh]
    exact zero_factor (valid_z hv).2
  rw [if_neg ha]
  apply third_factor hA
  have h0 : 1/2 ≤ point k := by
    simp only [cutOK, decide_eq_true_eq] at hcut
    have he : (16:ℝ) ≤ RegularMoment.edge k := by
      exact_mod_cast (hcut.resolve_left hb).resolve_left ha
    unfold RegularMoment.point
    linarith
  apply partial_enclosure hm hi hv hA der hy h0 _ (range_positive der (le_of_not_ge ha))
  · intro v hv he
    exact partial_kernel der (by rw [cast_pointQ]; exact point_nonneg _) hy hyr.1
      (by rw [cast_pointQ]; exact hv.1) he
  · have hw := width_span (a := pointQ k) (b := pointQ (k+1))
      (by rw [cast_pointQ, cast_pointQ]; exact (point_lt hk).le) hl hy hyr
    rw [cast_pointQ, cast_pointQ] at hw
    exact hw

end WeightedHilbert.RegularGrid
