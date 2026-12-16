import WeightedHilbert.RegularGridModel

/-!
# One step of the backward recursion

The tests on each new row prove the two differential bounds off finitely
many points. Value bounds include the right endpoint.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators
namespace WeightedHilbert.RegularGrid

open Stopping Regular

open RegularChanges Strings

variable {Y : Array Cell} {T U : Array Price} {M : Model}
variable {n : ℕ} {u : Fin n → ℂ} {i j : Fin n} {D y d p : ℝ}

theorem enclose_step (hM : ModelSpec u D M) (hY : PlanSpec Y)
    (hT : Encloses Y T (P (mass u) D i) D) (h : Passed M Y i.val T U) :
    Encloses Y U (entry (mass u) D i) D := by
  constructor
  · intro k hk y hy hp
    rw [h.equation k hk]
    exact update_value hY.mesh (hY.mesh.cells k hk) hM.d hT
      (hM.integrals (i := i) hY hk (h.edge k hk)) hy hp
  · obtain ⟨bad,hb⟩ := hT.win_deriv (n := n) hY.mesh
    refine ⟨bad,?_⟩
    intro k hk y hy hn
    obtain ⟨hn',hd⟩ := hb k hk y hy hn
    rw [h.equation k hk]
    exact update_deriv hM.maximum hM.positive hY.mesh (hY.mesh.cells k hk) hM.d hT
      (hM.integrals (i := i) hY hk (h.edge k hk)) hy hn' hd

lemma price_contains (hD : DBox.Contains D) {b : Box} (h : b.Contains (p-D)) :
    (DBox+b).Contains p := by
  have hx := hD.add h
  rw [add_sub_cancel] at hx
  exact hx

lemma smooth_derivative {Y : Box} {last : Bool} {H : Integrals} {q : Price}
    (hy : Y.Contains y) (hp : (DBox+q.off).Contains p) (hd : q.der.Contains d)
    (ho : smoothOK Y last H q = true) :
    (1-y)*d - p ≤ 3/4 ∧ 1/1000000 - Box.val H.save.lo ≤ d := by
  simp only [smoothOK, decide_eq_true_eq] at ho
  have hu := ((hp.sub ((Box.contains_one.sub hy).mul hd)).add contains_three_quarters).nonneg ho.1
  have hl := contains_epsilon.2.trans (Box.val_le_val.mpr ho.2.1)
  rw [Box.val_add] at hl
  exact ⟨by linarith only [hu],by linarith only [hl, hd.1]⟩

lemma smooth_price {Y : Box} {H : Integrals} {q : Price}
    (hp : (DBox+q.off).Contains p) (ho : smoothOK Y true H q = true) : 11/2 < p := by
  simp only [smoothOK, decide_eq_true_eq] at ho
  exact (contains_minimum.2.trans_lt (Box.val_lt_val.mpr (ho.2.2 trivial))).trans_le hp.1

lemma last_cell (hY : MeshSpec Y) :
    ∃ k < Y.size, Y[k]!.r = 1 ∧ (1:ℝ) ∈ Icc (Y[k]!.l:ℝ) Y[k]!.r := by
  have hk : Y.size-1 < Y.size := Nat.sub_lt hY.pos Nat.one_pos
  have hl := (Rat.cast_le (K := ℝ)).mpr (hY.cells _ hk).width.le
  exact ⟨_,hk,hY.right, by simpa [hY.right] using right_mem_Icc.mpr hl⟩

lemma smooth_step (hM : ModelSpec u D M) (hY : PlanSpec Y) (hij : i.val + 1 = j.val)
    (hU : Encloses Y U (P (mass u) D i) D) (h : Passed M Y j.val T U) :
    Smooth (mass u) D i j := by
  have hj : 0 < j.val := by omega
  constructor
  · obtain ⟨k,hk,hr,hy⟩ := last_cell hY.mesh
    have hs := h.smooth hj k hk
    rw [decide_eq_true hr] at hs
    exact smooth_price (price_contains hM.d (hU.value _ hk _ hy zero_lt_one)) hs
  · exact hM.saving i (by omega)
  obtain ⟨bad,hb⟩ := hU.deriv
  refine ⟨bad ∪ meshEnds Y,?_⟩
  intro y hy hn
  obtain ⟨k,hk,hx⟩ := hY.mesh.cover ⟨hy.1.le,hy.2⟩
  have hx' := interior_of_outside hk
    (fun hh => hn (Finset.mem_union.mpr (.inr hh))) (Ico_subset_Icc_self hx)
  obtain ⟨d,hd,hq⟩ := hb k hk _ hx' (fun hh => hn (Finset.mem_union.mpr (.inl hh)))
  have hp := price_contains hM.d (hU.value k hk _ (Ico_subset_Icc_self hx) hy.1)
  obtain ⟨hu,hl⟩ := smooth_derivative (contains_spanQ (Ico_subset_Icc_self hx)) hp hq
    (h.smooth hj k hk)
  have hs := (hM.integrals (i := j) hY hk (h.edge k hk)).saving hj y hx'
  exact ⟨d,hd,hu,(sub_le_sub_left hs _).trans hl⟩

structure RawBounds (raw : Ends) : Prop where
  limit : Box.val limitOne.lo ≤ raw.M 1 / σ
  profile : ∀ l r : ℚ, 1/200 ≤ l → l < r → r ≤ 1 → ∀ y ∈ Icc (l:ℝ) r,
    Box.val (entrance l r).lo ≤ raw.Z 1 (w σ y) / (1-(1-σ)*y)

lemma entry_step (hM : ModelSpec u D M) (hY : PlanSpec Y)
    {raw : Ends} (hraw : RawBounds raw) (hi : i.val = 0)
    (hU : Encloses Y U (entry (mass u) D i) D) (h : Passed M Y i.val T U) :
    BroadEntry raw (ray (mass u) D i) (ray (mass u) D i.rev) := by
  constructor
  · obtain ⟨k,hk,hr,hy⟩ := last_cell hY.mesh
    have hp := price_contains hM.d (hU.value _ hk _ hy zero_lt_one)
    have ho := h.entry hi k hk
    simp only [entryOK, decide_eq_true_eq] at ho
    exact (hp.2.trans (Box.val_le_val.mpr (ho.2 hr))).trans hraw.limit
  intro y hy
  obtain ⟨k,hk,hl,hx⟩ := hY.mesh.broad hy
  have hp := price_contains hM.d (hU.value k hk y hx ((by norm_num : (0:ℝ) < 1/200).trans_le hy.1))
  have ho := h.entry hi k hk
  simp only [entryOK, decide_eq_true_eq, panel, if_pos hl] at ho
  have hc := hY.mesh.cells k hk
  exact (hp.2.trans (Box.val_le_val.mpr (ho.1 hl))).trans
    (hraw.profile _ _ hl hc.width hc.one _ hx)

end WeightedHilbert.RegularGrid
