import WeightedHilbert.RegularGridWindow

/-!
# Soundness of the checked model and parameter panels

The model precomputes moment sums once per site. Its base checks include
the first savings inequality from the regular tests.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators
namespace WeightedHilbert.RegularGrid

open Stopping Regular

variable {Y : Array Cell} {T : Array Price} {M : Model} {s : State}
variable {n : ℕ} {u : Fin n → ℂ} {bm : Array Box} {i : Fin n} {D : ℝ}

lemma contains_three_quarters : (boxQ (3/4)).Contains (3/4) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using contains_boxQ (3/4)

lemma contains_epsilon : (boxQ (1/1000000)).Contains (1/1000000) := by
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using contains_boxQ (1/1000000)

lemma contains_minimum : (boxQ (11/2)).Contains (11/2) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using contains_boxQ (11/2)

structure PlanSpec (Y : Array Cell) : Prop where
  mesh : MeshSpec Y
  base : baseSaving.ok = true
  unit : unitShift.ok = true
  panels : ∀ k < Y.size, (vectors Y[k]!.l Y[k]!.r).ok = true ∧
    vGrid.all (cutOK Y[k]!.l Y[k]!.r) = true

lemma plan_spec (ho : setupOK Y (precompute Y) = true) : PlanSpec Y := by
  simp only [setupOK, Bool.and_eq_true] at ho
  obtain ⟨⟨⟨hg,hb⟩,hu⟩,ha⟩ := ho
  refine ⟨mesh_spec hg,hb,hu,?_⟩
  intro k hk
  have hh := Array.all_eq_true.mp ha k (by simpa [precompute] using hk)
  simp only [precompute, Array.getElem_map] at hh
  rw [getElem!_pos Y k hk]
  simpa only [panel, Bool.and_eq_true] using hh

structure ModelSpec (u : Fin n → ℂ) (D : ℝ) (M : Model) : Prop where
  size : M.n = n
  maximum : IsPhaseMax (grid n) 1 u
  positive : ∀ j, 0 < mass u j
  reflect : ∀ j, mass u j.rev = mass u j
  masses : ∀ j : Fin n, M.bm[j.val]!.Contains (mass u j)
  d : DBox.Contains D
  cache : CacheFor (mass u) M.C M.S
  saving : ∀ i : Fin n, i.val + 1 ≠ n →
    3/4 < ∫ v in Ioi (0:ℝ), R (mass u) i v / (max 1 v)^2

lemma model_spec (hn : n ≤ 55) (hmax : IsPhaseMax (grid n) 1 u)
    (hm : ∀ j, 0 < mass u j) (href : ∀ i, mass u i.rev = mass u i)
    (hb : ∀ j : Fin n, bm[j.val]!.Contains (mass u j)) (hD : DBox.Contains D)
    (hr : rowsOK n bm = true) (hY : PlanSpec Y)
    (ho : baseOK (model n bm (rows n bm)) = true) :
    ModelSpec u D (model n bm (rows n bm)) := by
  simp only [baseOK, Bool.and_eq_true, model] at ho
  have hC := make_cache hn hm hb hr ho.1 hY.unit
  refine ⟨rfl,hmax,hm,href,hb,hD,hC,?_⟩
  intro i hi
  have h := of_decide_eq_true (all_range ho.2 i.val (by omega))
  have hs := saving_lower hmax hm hi (hC.rows i) hY.base
  exact (contains_three_quarters.2.trans_lt (Box.val_lt_val.mpr h)).trans_le hs

lemma ModelSpec.integrals (hM : ModelSpec u D M) (hY : PlanSpec Y) {k : ℕ} (hk : k < Y.size)
    (ho : (cost M i.val (panel Y[k]!)).ok = true) :
    IntegralSpec (mass u) i Y[k]!.l Y[k]!.r (cost M i.val (panel Y[k]!)) := by
  simp only [cost, panel, hM.size] at ho ⊢
  exact integrals_spec (i := i) hM.maximum hM.positive hM.reflect hM.masses hM.cache
    (hY.mesh.cells k hk).zero (hY.panels k hk).1 (hY.panels k hk).2 ho

structure Passed (M : Model) (Y : Array Cell) (i : ℕ) (T U : Array Price) : Prop where
  equation : ∀ k < Y.size, U[k]! = update (spanQ Y[k]!.l Y[k]!.r)
      (weightBox Y[k]!.l Y[k]!.r) (cost M i (panel Y[k]!)) (window T Y[k]!)
  edge : ∀ k < Y.size, (cost M i (panel Y[k]!)).ok = true
  smooth : 0 < i → ∀ k < Y.size, smoothOK (spanQ Y[k]!.l Y[k]!.r)
    (decide (Y[k]!.r = 1)) (cost M i (panel Y[k]!)) U[k]! = true
  entry : i = 0 → ∀ k < Y.size, entryOK Y[k]! (panel Y[k]!).lower U[k]! = true

lemma advance_spec {j : ℕ} (ho : (advance M (precompute Y) j s).ok = true) :
    s.ok = true ∧ Passed M Y j s.prices (advance M (precompute Y) j s).prices := by
  simp only [advance, Bool.and_eq_true] at ho
  have he (k : ℕ) (hk : k < Y.size) :
      (compute M j s.prices (panel Y[k]!)).2 = true := by
    have h := Array.all_eq_true.mp ho.2 k (by simpa [precompute] using hk)
    simp only [Array.getElem_map, precompute] at h
    rwa [getElem!_pos Y k hk]
  have hu (k : ℕ) (hk : k < Y.size) :
      (advance M (precompute Y) j s).prices[k]! = (compute M j s.prices (panel Y[k]!)).1 := by
    simp only [advance, precompute]
    rw [getElem!_pos _ _ (by simpa using hk), Array.getElem_map, Array.getElem_map,
      Array.getElem_map, getElem!_pos Y k hk]
  refine ⟨ho.1,⟨hu,?_,?_,?_⟩⟩
  · intro k hk
    have h := he k hk
    simp only [compute, Bool.and_eq_true] at h
    exact h.1
  · intro hp k hk
    rw [hu k hk]
    have h := he k hk
    simp only [compute, if_neg hp.ne', Bool.and_eq_true] at h
    exact h.2
  · intro hz k hk
    rw [hu k hk]
    have h := he k hk
    simp only [compute, if_pos hz, Bool.and_eq_true] at h
    exact h.2

end WeightedHilbert.RegularGrid
