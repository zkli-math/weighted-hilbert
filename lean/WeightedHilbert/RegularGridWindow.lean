import WeightedHilbert.RegularGridMesh

/-!
# Propagation through the successor window

Values are enclosed at all positive arguments of a closed cell. Derivatives
are enclosed off a single finite exceptional set shared by the whole row.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators
namespace WeightedHilbert.RegularGrid

open Stopping Regular

variable {Y : Array Cell} {T : Array Price} {k : ℕ} {a : Cell}
variable {n : ℕ} {m : Fin n → ℝ} {u : Fin n → ℂ} {i j : Fin n}
variable {D y : ℝ} {f g : ℝ → ℝ}

def component (d : Bool) (p : Price) : Box := if d then p.der else p.off

lemma component_merge (d : Bool) (u v : Price) :
    component d (merge u v) = (component d u).hull (component d v) := by
  cases d <;> rfl

lemma windowAux_contains (d : Bool) {x : ℝ} {t f e : ℕ} (hl : f ≤ t) (hr : t ≤ f+e)
    (h : (component d T[t]!).Contains x) :
    (component d (windowAux T f e)).Contains x := by
  induction e with
  | zero =>
    have he : f = t := by omega
    subst t
    exact h
  | succ e ih =>
    rw [windowAux, component_merge]
    by_cases he : t = f+(e+1)
    · subst t
      exact h.hull_right _
    · exact (ih (by omega)).hull_left _

lemma window_contains (d : Bool) {x : ℝ} {t : ℕ} (hl : a.first ≤ t) (hr : t ≤ a.last)
    (h : (component d T[t]!).Contains x) :
    (component d (window T a)).Contains x :=
  windowAux_contains d hl (by omega : t ≤ a.first + (a.last-a.first)) h

structure Encloses (Y : Array Cell) (T : Array Price) (f : ℝ → ℝ) (D : ℝ) : Prop where
  value : ∀ k < Y.size, ∀ y ∈ Icc (Y[k]!.l:ℝ) Y[k]!.r,
    0 < y → T[k]!.off.Contains (f y - D)
  deriv : ∃ bad : Finset ℝ, ∀ k < Y.size, ∀ y ∈ Ioo (Y[k]!.l:ℝ) Y[k]!.r, y ∉ bad →
    ∃ d, HasDerivAt f d y ∧ T[k]!.der.Contains d

lemma Encloses.transfer (hY : MeshSpec Y) (h : Encloses Y T f D)
    (he : ∀ y : ℝ, 0 < y → g =ᶠ[𝓝 y] f) :
    Encloses Y T g D := by
  constructor
  · intro k hk y hy hp
    rw [(he y hp).eq_of_nhds]
    exact h.value k hk y hy hp
  · obtain ⟨bad,hb⟩ := h.deriv
    refine ⟨bad,?_⟩
    intro k hk y hy hyb
    have hp := (Rat.cast_nonneg.mpr (hY.cells k hk).zero).trans_lt hy.1
    obtain ⟨d,hd,ht⟩ := hb k hk y hy hyb
    exact ⟨d,hd.congr_of_eventuallyEq (he y hp),ht⟩

lemma Encloses.win_value (hY : MeshSpec Y) (hc : CellSpec Y k a) (h : Encloses Y T f D)
    (hy : y ∈ Icc (a.l:ℝ) a.r) (hp : 0 < y) :
    (window T a).off.Contains (f (nextArg y) - D) := by
  obtain ⟨t,ht,he,hy'⟩ := hY.successor hc hy
  exact window_contains (a := a) (T := T) false ht he
    (h.value t (he.trans_lt hc.bound) _ hy' (next_mem hp).1)

lemma Encloses.win_deriv (hY : MeshSpec Y) (h : Encloses Y T f D) :
    ∃ bad : Finset ℝ, ∀ k < Y.size, ∀ y ∈ Ioo (Y[k]!.l:ℝ) Y[k]!.r, y ∉ bad →
      y ∉ breaks n ∧ ∃ d, HasDerivAt f d (nextArg y) ∧ (window T Y[k]!).der.Contains d := by
  obtain ⟨bad,hb⟩ := h.deriv
  refine ⟨breaks n ∪ pullback (bad ∪ meshEnds Y),?_⟩
  intro k hk y hy hn
  have hc := hY.cells k hk
  have hp := (Rat.cast_nonneg.mpr hc.zero).trans_lt hy.1
  have h1 := outside_pullback hp (s := bad ∪ meshEnds Y)
    (fun hh => hn (Finset.mem_union.mpr (.inr hh)))
  obtain ⟨t,ht,he,hy'⟩ := hY.successor hc (Ioo_subset_Icc_self hy)
  have ht' := he.trans_lt hc.bound
  have h2 := interior_of_outside (k := t) ht' (y := nextArg y)
    (fun hh => h1 (Finset.mem_union.mpr (.inr hh))) hy'
  obtain ⟨d,hd,hc'⟩ := hb t ht' _ h2 (fun hh => h1 (Finset.mem_union.mpr (.inl hh)))
  exact ⟨(fun hh => hn (Finset.mem_union.mpr (.inl hh))),d,hd,
    window_contains (a := Y[k]!) (T := T) true ht he hc'⟩

lemma weight_contains {l r : ℚ} (hl : 0 ≤ l) (hy : y ∈ Icc (l:ℝ) r) :
    (weightBox l r).Contains (weight y) := by
  have h0 : 0 ≤ (l:ℝ) := Rat.cast_nonneg.mpr hl
  apply contains_spanQ
  simp only [weightQ, weight, Rat.cast_div, Rat.cast_one, Rat.cast_add, mem_Icc]
  exact ⟨one_div_le_one_div_of_le (by linarith [hy.1]) (by linarith [hy.2]),
    one_div_le_one_div_of_le (by linarith) (by linarith [hy.1])⟩

lemma update_value (hY : MeshSpec Y) (hc : CellSpec Y k a) (hD : DBox.Contains D)
    (h : Encloses Y T (P m D i) D) {H : Integrals} (hi : IntegralSpec m i a.l a.r H)
    (hy : y ∈ Icc (a.l:ℝ) a.r) (hp : 0 < y) :
    (update (spanQ a.l a.r) (weightBox a.l a.r) H (window T a)).off.Contains
      (entry m D i y - D) := by
  rw [entry_offset _ _ _ hp.le]
  have hw := weight_contains hc.zero hy
  have hz := h.win_value hY hc hy hp
  exact ((contains_spanQ hy).mul ((hi.value _ hy hp).sub (hD.mul hw))).add (hz.mul hw)

lemma update_deriv (hmax : IsPhaseMax (grid n) 1 u) (hm : ∀ j, 0 < mass u j)
    (hY : MeshSpec Y) (hc : CellSpec Y k a) (hD : DBox.Contains D)
    (h : Encloses Y T (P (mass u) D i) D) {H : Integrals}
    (hi : IntegralSpec (mass u) i a.l a.r H)
    (hy : y ∈ Ioo (a.l:ℝ) a.r) (hn : y ∉ breaks n)
    (hg : ∃ d, HasDerivAt (P (mass u) D i) d (nextArg y) ∧ (window T a).der.Contains d) :
    ∃ d, HasDerivAt (entry (mass u) D i) d y ∧
      (update (spanQ a.l a.r) (weightBox a.l a.r) H (window T a)).der.Contains d := by
  have hp := (Rat.cast_nonneg.mpr hc.zero).trans_lt hy.1
  have hw := weight_contains hc.zero (Ioo_subset_Icc_self hy)
  have hz := h.win_value hY hc (Ioo_subset_Icc_self hy) hp
  obtain ⟨d,hd,ht⟩ := hg
  exact ⟨_,entry_derivative hmax hm hp hn hd,
    ((hi.deriv _ hy).sub (((hD.add hz).mul hw).mul hw)).add (((ht.mul hw).mul hw).mul hw)⟩

end WeightedHilbert.RegularGrid
