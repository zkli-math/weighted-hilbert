import WeightedHilbert.RegularGridPropagation

/-!
# The regular profile tests of Appendix C.3

The numerical premises are explicit Boolean equalities. Their implications
for the continuous price and its derivatives hold on arbitrary checked meshes.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators
namespace WeightedHilbert.RegularGrid

open Stopping Regular

open RegularChanges Strings
variable {Y : Array Cell} {T : Array Price} {M : Model} {raw : Ends}
variable {n k : ℕ} {u : Fin n → ℂ} {m : Fin n → ℝ} {i j : Fin n} {D : ℝ}

lemma terminal_encloses (Y : Array Cell) (m : Fin n → ℝ) (D : ℝ)
    (hi : i.val+1 = n) :
    Encloses Y (Array.replicate (precompute Y).size terminal) (P m D i) D := by
  have hp : P m D i = fun _ => D := funext (P_last m D hi)
  have he (a : ℕ) (ha : a < Y.size) :
      (Array.replicate (precompute Y).size terminal)[a]! = terminal := by
    rw [getElem!_pos _ _ (by simpa [precompute] using ha), Array.getElem_replicate]
  rw [hp]
  constructor
  · intro a ha y _ _
    rw [he a ha, sub_self]
    exact Box.contains_zero
  · refine ⟨∅,?_⟩
    intro a ha y _ _
    rw [he a ha]
    exact ⟨0,hasDerivAt_const _ _,Box.contains_zero⟩

/-- After k steps the table contains the price immediately before the processed
sites. Every internal edge covered so far has both differential estimates. -/
structure Processed (m : Fin n → ℝ) (D : ℝ) (raw : Ends) (Y : Array Cell)
    (k : ℕ) (T : Array Price) : Prop where
  price : ∀ i : Fin n, i.val+1+k = n → Encloses Y T (P m D i) D
  smooth : ∀ i j : Fin n, i.val+1 = j.val → n ≤ j.val+k → Smooth m D i j
  broad : k = n → ∀ i : Fin n, i.val = 0 → BroadEntry raw (ray m D i) (ray m D i.rev)

lemma sweep_spec (hM : ModelSpec u D M) (hY : PlanSpec Y) (hraw : RawBounds raw)
    (hk : k ≤ n) (ho : (sweep M (precompute Y) k).ok = true) :
    Processed (mass u) D raw Y k (sweep M (precompute Y) k).prices := by
  induction k with
  | zero =>
    refine ⟨?_,?_,?_⟩
    · intro i hi
      exact terminal_encloses Y _ _ (i := i) (by omega)
    · intro i j _ _
      omega
    · intro _ i _
      omega
  | succ k ih =>
    let j : Fin n := ⟨n-(k+1),by omega⟩
    have hj : j.val + 1 + k = n := by dsimp [j]; omega
    have he : M.n - (k+1) = j.val := by rw [hM.size]
    rw [sweep,he] at ho ⊢
    obtain ⟨hs,hp⟩ := advance_spec ho
    have hprev := ih (by omega) hs
    have hnew := enclose_step (i := j) hM hY (hprev.price j hj) hp
    have hpr (i : Fin n) (hij : i.val+1 = j.val) :=
      hnew.transfer hY.mesh (g := P (mass u) D i)
        (fun _ hy => price_near (mass u) D hij hy)
    constructor
    · intro i hi
      exact hpr i (by omega)
    · intro i t hit ht
      by_cases heq : t = j
      · subst t
        exact smooth_step hM hY hit (hpr _ hit) hp
      · have hne : t.val ≠ j.val := fun h => heq (Fin.ext h)
        exact hprev.smooth i t hit (by omega)
    · intro h i hi
      have heq : i = j := Fin.ext (by omega)
      subst i
      exact entry_step hM hY hraw hi hnew hp

/-- The regular tests, except for the near-zero entrance proved in Appendix C.2. -/
theorem sweep_checked {n : ℕ} {u : Fin n → ℂ} {D : ℝ} {bm : Array Box}
    {Y : Array Cell} {raw : Ends}
    (hn : n ≤ 55) (hmax : IsPhaseMax (grid n) 1 u)
    (hm : ∀ j, 0 < mass u j) (href : ∀ i, mass u i.rev = mass u i)
    (hb : ∀ j : Fin n, bm[j.val]!.Contains (mass u j)) (hD : DBox.Contains D)
    (hr : rowsOK n bm = true) (hs : setupOK Y (precompute Y) = true)
    (hc : c3Check (precompute Y) n bm (rows n bm) = true)
    (hM : Box.val limitOne.lo ≤ raw.M 1 / σ)
    (hZ : ∀ l r : ℚ, 1/200 ≤ l → l < r → r ≤ 1 → ∀ y ∈ Icc (l:ℝ) r,
      Box.val (entrance l r).lo ≤ raw.Z 1 (w σ y)/(1-(1-σ)*y)) :
    (∀ i j : Fin n, i.val+1 = j.val → Smooth (mass u) D i j) ∧
    (∀ i : Fin n, i.val = 0 →
      BroadEntry raw (ray (mass u) D i) (ray (mass u) D i.rev)) := by
  have hy := plan_spec hs
  simp only [c3Check, Bool.and_eq_true] at hc
  have hmodel := model_spec hn hmax hm href hb hD hr hy hc.1
  have h := sweep_spec hmodel hy (raw := raw) ⟨hM,hZ⟩ le_rfl hc.2
  exact ⟨fun i j hij => h.smooth i j hij (by omega),h.broad rfl⟩

end WeightedHilbert.RegularGrid
