import WeightedHilbert.RegularGridDot

/-!
# The derivative and savings bounds on a parameter interval

Open intervals are used for the derivative. The moving endpoint stays in
one fixed displacement range, except on the first cell where the tail
estimate suffices. The value enclosure holds at both endpoints for y positive.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators
namespace WeightedHilbert.RegularGrid

open Stopping Regular

open RegularMoment (point)
open Strings (η)

variable {n k : ℕ} {m : Fin n → ℝ} {u : Fin n → ℂ} {i : Fin n}
variable {A : Prepared} {bm : Array Box} {l r : ℚ} {y : ℝ}

lemma inBandQ_true (h : inBandQ (pointQ k) (pointQ (k+1)) = true) : InBand k := by
  simp only [inBandQ, decide_eq_true_eq] at h
  intro v hv
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · have ha' : 3/8 ≤ point k := by
      simpa only [Rat.cast_div, Rat.cast_ofNat, cast_pointQ] using (Rat.cast_le (K := ℝ)).mpr ha
    have hb' : point (k+1) ≤ 1/2 := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, cast_pointQ] using
        (Rat.cast_le (K := ℝ)).mpr hb
    exact Or.inl ⟨ha'.trans hv.1.le,hv.2.le.trans hb'⟩
  · have ha' : 25/32 ≤ point k := by
      simpa only [Rat.cast_div, Rat.cast_ofNat, cast_pointQ] using (Rat.cast_le (K := ℝ)).mpr ha
    have hb' : point (k+1) ≤ 16 := by
      simpa only [Rat.cast_ofNat, cast_pointQ] using (Rat.cast_le (K := ℝ)).mpr hb
    exact Or.inr ⟨ha'.trans hv.1.le,hv.2.le.trans hb'⟩

lemma saving_lower (hmax : IsPhaseMax (grid n) 1 u) (hm : ∀ j, 0 < mass u j)
    (hi : i.val + 1 ≠ n) (hA : Certified (mass u) i A) (hv : baseSaving.ok = true) :
    Box.val (saved baseSaving A).lo ≤
      ∫ v in Ioi (0:ℝ), R (mass u) i v / (max 1 v)^2 := by
  refine (save_contains hA (back := false) (l := 0) (r := 1) hv).1.trans
    (saving_le hmax hm hi ?_)
  intro k hk
  simp only [saveQ, Bool.false_eq_true, if_false]
  split_ifs with hb
  · exact Or.inr ⟨inBandQ_true hb, le_of_eq (by simp)⟩
  · simp

lemma saving_back_lower (hmax : IsPhaseMax (grid n) 1 u) (hm : ∀ j, 0 < mass u j)
    (hi : i.val + 1 ≠ n) (hA : Certified (mass u) i A)
    (hv : (prepare (saveVec true l r)).ok = true) (hy : 0 < y) (hyr : y ∈ Icc (l:ℝ) r) :
    Box.val (saved (prepare (saveVec true l r)) A).lo ≤
      ∫ v in Ioo (0:ℝ) (edge y), R (mass u) i v / (1-η*y*v)^2 := by
  refine (save_contains hA hv).1.trans (saving_back_le hmax hm hi hy hyr ?_)
  intro k hk
  simp only [saveQ, if_true]
  split_ifs with hb hc
  · refine Or.inr ⟨inBandQ_true hb,?_, le_of_eq (by simp [η])⟩
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, cast_pointQ] using
      (Rat.cast_le (K := ℝ)).mpr hc
  · simp
  · simp

lemma edge_box_contains (hl : 0 < l) (hy : y ∈ Ioo (l:ℝ) r) :
    (edgeBox l r).Contains (edge y) := by
  have hl' : 0 < (l:ℝ) := Rat.cast_pos.mpr hl
  have hy' := hl'.trans hy.1
  apply contains_spanQ
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_one, Rat.cast_ofNat, edge, mem_Icc]
  exact ⟨one_div_le_one_div_of_le (by positivity) (by linarith [hy.2]),
    one_div_le_one_div_of_le (by positivity) (by linarith [hy.1])⟩

lemma edge_inOrder {s : ℕ} (hl : 0 < l) (hy : y ∈ Ioo (l:ℝ) r)
    (hd : (s:ℚ) ≤ 1/r ∧ (n ≤ s+1 ∨ 1/l ≤ (s:ℚ)+1)) :
    RegularMoment.InOrder n s (edge y) := by
  have hl' : 0 < (l:ℝ) := Rat.cast_pos.mpr hl
  have hy' := hl'.trans hy.1
  have he : 2*edge y = 1/y := by unfold edge; field_simp
  refine ⟨edge_pos hy',?_,?_⟩
  · have ht : (s:ℝ) ≤ 1/(r:ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr hd.1
    rw [he]
    exact ht.trans (one_div_le_one_div_of_le hy' hy.2.le)
  rcases hd.2 with h|h
  · exact Or.inl h
  have ht : 1/(l:ℝ) ≤ (s:ℝ)+1 := by simpa using (Rat.cast_le (K := ℝ)).mpr h
  rw [he]
  exact Or.inr ((one_div_lt_one_div_of_lt hl' hy.1).trans_le ht)

lemma edge_contains (hm : ∀ j, 0 < m j) (hb : ∀ j : Fin n, bm[j.val]!.Contains (m j))
    (hl : 0 ≤ l) (hy : y ∈ Ioo (l:ℝ) r)
    (ho : edgeOK n bm i.val l r = true) :
    (edgeTerm n bm i.val l r).Contains (4 * edge y * K m i (edge y)) := by
  have hy' := (Rat.cast_nonneg.mpr hl).trans_lt hy.1
  rcases hl.eq_or_lt with h|h
  · rw [edgeTerm, edgeChecked, if_pos h.symm]
    have h8 : (8:Box).Contains 8 := by
      simpa only [Nat.cast_ofNat] using Box.contains_nat 8
    apply ((h8.mul (hb i)).mul (contains_boxQ r)).err_of_abs
    exact (boundary_bound hm i hy').trans ((mul_le_mul_of_nonneg_left hy.2.le
      (by have := hm i; positivity)).trans (le_abs_self _))
  · simp only [edgeOK, edgeChecked, if_neg h.ne', Bool.and_eq_true, decide_eq_true_eq] at ho
    rw [edgeTerm, edgeChecked, if_neg h.ne']
    have h4 : (4:Box).Contains 4 := by
      simpa only [Nat.cast_ofNat] using Box.contains_nat 4
    have hx := edge_box_contains h hy
    exact (h4.mul hx).mul
      (RegularMoment.range_contains (edge_inOrder h hy ho.1) hb i hx ho.2)

structure CacheFor (m : Fin n → ℝ) (C : Array Prepared) (S : Array Box) : Prop where
  rows : ∀ i : Fin n, Certified m i C[i.val]!
  sums : ∀ i : Fin n, S[i.val]!.Contains (shiftSum m i)

theorem make_cache (hn : n ≤ 55) (hm : ∀ i, 0 < m i)
    (hb : ∀ j : Fin n, bm[j.val]!.Contains (m j)) (ho : rowsOK n bm = true)
    (hv : allValid (cache (rows n bm)) = true) (hu : unitShift.ok = true) :
    CacheFor m (cache (rows n bm)) (shifts (cache (rows n bm))) := by
  have hc := cache_certified hn hm hb ho hv
  refine ⟨hc,?_⟩
  intro i
  have he : (shifts (cache (rows n bm)))[i.val]! = shift (cache (rows n bm))[i.val]! := by
    rw [shifts, getElem!_pos _ _ (by simp [cache, rows]), Array.getElem_map,
      getElem!_pos _ _ (by simp [cache, rows])]
  rw [he]
  exact shift_contains (hc i) hu

variable {C : Array Prepared} {S : Array Box}

structure IntegralSpec (m : Fin n → ℝ) (i : Fin n) (l r : ℚ) (H : Integrals) : Prop where
  value : ∀ y ∈ Icc (l:ℝ) r, 0 < y → H.J.Contains (J₀ m i y)
  deriv : ∀ y ∈ Ioo (l:ℝ) r, H.E.Contains (E m i y)
  saving : 0 < i.val → ∀ y ∈ Ioo (l:ℝ) r, Box.val H.save.lo ≤
    ∫ v in Ioo (0:ℝ) (edge y), R m i.rev v/(1-η*y*v)^2

theorem integrals_spec (hmax : IsPhaseMax (grid n) 1 u) (hm : ∀ j, 0 < mass u j)
    (href : ∀ i, mass u i.rev = mass u i) (hb : ∀ j : Fin n, bm[j.val]!.Contains (mass u j))
    (hc : CacheFor (mass u) C S)
    (hl : 0 ≤ l) (hv : (vectors l r).ok = true) (hcut : vGrid.all (cutOK l r) = true)
    (ho : (integrals n bm i.val l r C S (vectors l r)).ok = true) :
    IntegralSpec (mass u) i l r (integrals n bm i.val l r C S (vectors l r)) := by
  have hi := K_int hmax hm
  have he : edgeOK n bm i.rev.val l r = true := ho
  simp only [Kernels.ok, vectors, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := hv
  constructor
  · intro y hy hp
    rw [← total_J]
    exact boundTotal_contains hm href hi (hc.rows i) (hc.rows i.rev) (hb i) (hc.sums i)
      h1 h2 hl hp hy hcut
  · intro y hy
    rw [← total_E]
    have hp := (Rat.cast_nonneg.mpr hl).trans_lt hy.1
    exact (boundTotal_contains hm href hi (hc.rows i) (hc.rows i.rev) (hb i) (hc.sums i)
      h3 h4 hl hp (Ioo_subset_Icc_self hy) hcut).sub (edge_contains (i := i.rev) hm hb hl hy he)
  · intro hpos y hy
    have hr : i.rev.val + 1 ≠ n := by rw [Fin.val_rev]; omega
    exact saving_back_lower hmax hm hr (hc.rows i.rev) h5
      ((Rat.cast_nonneg.mpr hl).trans_lt hy.1) (Ioo_subset_Icc_self hy)

end WeightedHilbert.RegularGrid
