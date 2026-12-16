import WeightedHilbert.RegularGridChord
import WeightedHilbert.RegularDerivPrice
import WeightedHilbert.RegularMomentGrid

/-!
# Two moment estimates on whole and cut cells

Appendix C.3. The signed kernel is enclosed by the same two moment
rules as the positive one. Partial cells are integrated only over the
portion below the moving cutoff.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators
namespace WeightedHilbert.RegularGrid

open Stopping Regular

variable {n : ℕ}
open RegularMoment (left right point)

def fullTerm (der : Bool) (k : ℝ → ℝ) (c v : ℝ) : ℝ := kernel der (c*v) * k v

def cutTerm (der : Bool) (k : ℝ → ℝ) (y : ℝ) : ℝ → ℝ :=
  (Ioo 0 (edge y)).indicator (fullTerm der k (-y))

def cellSum (der : Bool) (k : ℝ → ℝ) (c a b : ℝ) : ℝ :=
  ∫ v in Ioo a b, fullTerm der k c v

def cutSum (der : Bool) (k : ℝ → ℝ) (y a b : ℝ) : ℝ :=
  ∫ v in Ioo a b, cutTerm der k y v

lemma ker_meas (der : Bool) : Measurable (kernel der) := by
  cases der
  · exact fKer_meas
  · exact gKer_meas

lemma ker_bdd (der : Bool) {z : ℝ} (hz : -(1/2) ≤ z) : |kernel der z| ≤ 12 := by
  cases der
  · exact (fKer_backward hz).trans (by norm_num)
  · rcases le_total z 0 with h|h
    · exact gKer_backward hz h
    · exact (gKer_forward h).trans (by norm_num)

lemma full_int {k : ℝ → ℝ} (hi : IntegrableOn k (Ioi 0)) (der : Bool)
    {s : Set ℝ} (hs : MeasurableSet s) (h₀ : s ⊆ Ioi 0) {c : ℝ}
    (hc : ∀ v ∈ s, -(1/2) ≤ c*v) : IntegrableOn (fullTerm der k c) s := by
  refine Integrable.bdd_mul' (c := 12) (hi.mono_set h₀)
    ((ker_meas der).comp (measurable_const.mul measurable_id)).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem hs fun v hv => ?_
  rw [Real.norm_eq_abs]
  exact ker_bdd der (hc _ hv)

lemma full_int_pos {k : ℝ → ℝ} (hi : IntegrableOn k (Ioi 0))
    (der : Bool) {y : ℝ} (hy : 0 < y) : IntegrableOn (fullTerm der k y) (Ioi 0) :=
  full_int hi der measurableSet_Ioi (Subset.refl _)
    (fun v hv => le_trans (by norm_num) (mul_pos hy hv).le)

lemma cut_full_int {k : ℝ → ℝ} (hi : IntegrableOn k (Ioi 0))
    (der : Bool) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fullTerm der k (-y)) (Ioo 0 (edge y)) := by
  refine full_int hi der measurableSet_Ioo Ioo_subset_Ioi_self ?_
  intro v hv
  rw [neg_mul, neg_le_neg_iff]
  exact ((edge_lt hy).mp hv.2).le

lemma cut_int {k : ℝ → ℝ} (hi : IntegrableOn k (Ioi 0)) (der : Bool)
    {y : ℝ} (hy : 0 < y) : Integrable (cutTerm der k y) :=
  (integrable_indicator_iff measurableSet_Ioo).mpr (cut_full_int hi der hy)

lemma chord_int {m : Fin n → ℝ} {i : Fin n} {a b : ℝ}
    (hi : IntegrableOn (K m i) (Ioi 0)) (ha : 0 ≤ a) (hab : a < b) (x y : ℝ) :
    IntegrableOn (fun v => chordAt a b x y v * K m i v) (Ioo a b) := by
  have hh := ((RegularMoment.left_int hi ha hab).const_mul x).add
    ((RegularMoment.right_int hi ha hab).const_mul y)
  exact hh.congr (Eventually.of_forall fun v => by simp only [chordAt, Pi.add_apply]; ring)

lemma chord_add (x y t : ℝ) {a b : ℝ} (hab : a < b) (v : ℝ) :
    chordAt a b (x+t) (y+t) v = chordAt a b x y v + t := by
  have hp := sub_pos.mpr hab
  unfold chordAt
  field_simp
  ring

/-- Both endpoint coefficients can be enlarged by the same symmetric error. -/
theorem full_bounds {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {i : Fin n}
    (hi : IntegrableOn (K m i) (Ioi 0)) (der : Bool) {a b c d Y : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hd : -(1/2) ≤ d) (hY : |c| ≤ Y)
    (hc : ∀ t ∈ Icc a b, d ≤ c*t) :
    let A := kernel der (c*a)
    let B := kernel der (c*b)
    let e := cellError der d Y a b
    (A + -e) * left m i a b + (B + -e) * right m i a b ≤ cellSum der (K m i) c a b ∧
      cellSum der (K m i) c a b ≤
        (A + e) * left m i a b + (B + e) * right m i a b := by
  have hh : 0 < 1+d := by linarith
  have hint := full_int hi der measurableSet_Ioo (s := Ioo a b)
    (fun v hv => ha.trans_lt hv.1) (c := c) (fun t ht => hd.trans (hc t (Ioo_subset_Icc_self ht)))
  have hb (v : ℝ) (hv : v ∈ Ioo a b) :=
    abs_le.mp (kernel_chord der hab hh hY hc (Ioo_subset_Icc_self hv))
  dsimp only
  rw [RegularMoment.chord hi ha hab, RegularMoment.chord hi ha hab]
  constructor
  · refine setIntegral_mono_on (chord_int hi ha hab _ _) hint measurableSet_Ioo ?_
    intro v hv
    refine mul_le_mul_of_nonneg_right ?_ (K_pos hm i (ha.trans_lt hv.1)).le
    change chordAt a b (kernel der (c*a) + -cellError der d Y a b)
      (kernel der (c*b) + -cellError der d Y a b) v ≤ _
    rw [chord_add _ _ _ hab]
    linarith [(hb v hv).1]
  · refine setIntegral_mono_on hint (chord_int hi ha hab _ _) measurableSet_Ioo ?_
    intro v hv
    refine mul_le_mul_of_nonneg_right ?_ (K_pos hm i (ha.trans_lt hv.1)).le
    change _ ≤ chordAt a b (kernel der (c*a) + cellError der d Y a b)
      (kernel der (c*b) + cellError der d Y a b) v
    rw [chord_add _ _ _ hab]
    linarith [(hb v hv).2]

lemma cut_subinterval (der : Bool) (k : ℝ → ℝ) (y : ℝ) {a : ℝ}
    (ha : 0 ≤ a) (b : ℝ) :
    cutSum der k y a b = cellSum der k (-y) a (min b (edge y)) := by
  rw [cutSum, cutTerm, setIntegral_indicator measurableSet_Ioo, Ioo_inter_Ioo, max_eq_left ha]
  rfl

lemma cut_whole (der : Bool) (k : ℝ → ℝ) {y a b : ℝ}
    (ha : 0 ≤ a) (hy : 0 < y) (hb : y*b ≤ 1/2) :
    cutSum der k y a b = cellSum der k (-y) a b := by
  rw [cut_subinterval der k y ha, min_eq_left ((edge_le hy).mpr hb)]

lemma cut_empty (der : Bool) (k : ℝ → ℝ) {y a b : ℝ}
    (ha : 0 ≤ a) (hy : 0 < y) (hb : 1/2 ≤ y*a) :
    cutSum der k y a b = 0 := by
  have h : edge y ≤ a := by rw [← not_lt, edge_lt hy]; exact not_lt_of_ge hb
  rw [cut_subinterval der k y ha, cellSum, Ioo_eq_empty_of_le ((min_le_right b _).trans h)]
  simp

def width (a b y : ℝ) : ℝ := max (min b (edge y)-a) 0

lemma width_anti (a b : ℝ) {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) :
    width a b r ≤ width a b l := by
  exact max_le_max (sub_le_sub (min_le_min le_rfl (one_div_le_one_div_of_le
    (by positivity : 0 < 2*l) (by linarith : 2*l ≤ 2*r))) le_rfl) le_rfl

lemma cut_bracket {k : ℝ → ℝ} (hi : IntegrableOn k (Ioi 0))
    (der : Bool) {y a b lo hi' : ℝ} (hy : 0 < y) (ha : 0 ≤ a)
    (h : ∀ v ∈ Ioo a b, v < edge y →
      lo ≤ fullTerm der k (-y) v ∧ fullTerm der k (-y) v ≤ hi') :
    width a b y * lo ≤ cutSum der k y a b ∧ cutSum der k y a b ≤ width a b y * hi' := by
  rw [cut_subinterval der k y ha, cellSum]
  have hc (c : ℝ) : (∫ _ in Ioo a (min b (edge y)), c) = width a b y * c := by
    rw [setIntegral_const, Real.volume_real_Ioo, smul_eq_mul]
    rfl
  have hs : Ioo a (min b (edge y)) ⊆ Ioo 0 (edge y) :=
    Ioo_subset_Ioo ha (min_le_right _ _)
  have hg := (cut_full_int hi der hy).mono_set hs
  have hh (c : ℝ) : IntegrableOn (fun _ => c) (Ioo a (min b (edge y))) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hh' (v : ℝ) (hv : v ∈ Ioo a (min b (edge y))) :=
    h v ⟨hv.1, lt_of_lt_of_le hv.2 (min_le_left _ _)⟩ (hs hv).2
  rw [← hc lo, ← hc hi']
  exact ⟨setIntegral_mono_on (hh lo) hg measurableSet_Ioo (fun v hv => (hh' v hv).1),
    setIntegral_mono_on hg (hh hi') measurableSet_Ioo (fun v hv => (hh' v hv).2)⟩

end WeightedHilbert.RegularGrid
