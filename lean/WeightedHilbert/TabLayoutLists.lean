import WeightedHilbert.TabLayoutEnds
import WeightedHilbert.TabLayoutPairs
import WeightedHilbert.TabLayoutOrders

/-!
# Verification of a physical list and its reverse

At a gap k+1 the backward directed pair uses the reverse row at the
site k+1 followed by the reverse row at site k. Both directions use
the same Boolean for a marked gap.
-/
noncomputable section
namespace WeightedHilbert.Tab.Layout
open Strings

variable {d : Layout} {mesh : List ℕ} {K L : ℕ → List ℕ}
  {J : D4Values} {n g k : ℕ} {a b : Label} {w : Search} {xs : Array ℕ}

private structure Site (d : Layout) (J : D4Values) (w : Search) (xs : Array ℕ)
    (n : ℕ) (a b : Label) (g k : ℕ) : Prop where
  valid : xs[k]! < d.rows.size
  left : k = 0 → d.endCheck J a.val xs[k]! = true
  right : k+1 = n → d.endCheck J b.val d.rev[xs[k]!]! = true
  edge : k+1 < n →
    d.compare J w xs[k]! xs[k+1]! (decide (g = k+1))
      (decide (k = 0) && oddEnd a.val) (decide (k+2 = n) && oddEnd b.val) = true ∧
    d.compare J w d.rev[xs[k+1]!]! d.rev[xs[k]!]! (decide (g = k+1))
      (decide (k+2 = n) && oddEnd b.val) (decide (k = 0) && oddEnd a.val) = true

private theorem site (h : d.siteCheck J w ⟨n,a.val,b.val,g⟩ xs k = true) :
    Site d J w xs n a b g k := by
  simp only [siteCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hv,ha⟩,hb⟩,hh⟩ := h
  refine ⟨hv,fun e => ?_,fun e => ?_,fun e => ?_⟩
  · rwa [if_pos e] at ha
  · rwa [if_pos e] at hb
  · rwa [if_pos e,Bool.and_eq_true] at hh

theorem Checked.raw (h : d.Checked mesh K L J)
    (hc : d.listCheck J w ⟨n,a.val,b.val,g⟩ xs = true) :
    RawRows (knots d.X) d.ends a b g
      (fun i : Fin n => d.row mesh K L xs[i.val]!)
      (fun i : Fin n => d.row mesh K L d.rev[xs[i.val]!]!) := by
  simp only [listCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hc
  have s (i : Fin n) : Site d J w xs n a b g i.val := site (hc.2 i.val i.isLt)
  refine ⟨fun i => h.valid (s i).valid,fun i => h.valid (h.data.rev _ (s i).valid),
    fun i => h.data.price (s i).valid,?_,?_,?_,?_⟩
  · intro i hi
    exact h.endpoint (a := a) (s i).valid ((s i).left hi)
  · intro i hi
    have r := h.endpoint (a := b) (h.data.rev _ (s i).valid) ((s i).right hi)
    unfold target at r
    rw [h.data.inv _ (s i).valid] at r
    exact r
  · intro i j hij
    have hi := (s i).valid
    have hj := (s j).valid
    have hend : i.val+2 = j.val+1 := by omega
    obtain ⟨hf,hb⟩ := (s i).edge (by omega)
    rw [hend,hij] at hf hb
    have left : (decide (i.val = 0) && oddEnd a.val) = true →
        i.val = 0 ∧ Small a := by simp only [Bool.and_eq_true,decide_eq_true_eq,oddEnd_iff,imp_self]
    have right : (decide (j.val+1 = n) && oddEnd b.val) = true →
        j.val+1 = n ∧ Small b := by simp only [Bool.and_eq_true,decide_eq_true_eq,oddEnd_iff,imp_self]
    have r := h.pair (h.data.rev _ hj) (h.data.rev _ hi) right left hb
    rw [h.data.inv _ hi] at r
    exact ⟨h.pair hi hj left right hf,r⟩
  · intro hn i j hi hj
    simp only [hi,hj,hc.1.2 hn,and_self]

theorem Checked.table (h : d.Checked mesh K L J) (hc : d.listsCheck J = true)
    {κ c : ℝ} (hκ : 1 ≤ κ) (hbudget : κ*T₀ ≤ Real.pi*c) :
    TableCertificate (scaleEnds κ (liftEnds d.ends)) c := by
  intro n a b g hn hn' he hm
  obtain ⟨xs,hx⟩ := checked_list hc hn hn' he hm
  have hr := h.raw (a := a) (b := b) hx
  exact ⟨_,_,hr.scaled h.data.ends_valid hκ hbudget⟩

end WeightedHilbert.Tab.Layout
