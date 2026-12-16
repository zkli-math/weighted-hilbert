import WeightedHilbert.TabScale

/-!
# Both directions on a physical list of raw rows

A marked gap uses the upper bound η on the smaller of its two ratios.
The assertions f and b mean that the corresponding ratio is forced
to one. Reversing the direction exchanges these two assertions while
keeping the mark on the same physical gap.
-/
noncomputable section
open Set
namespace WeightedHilbert.Tab
open Strings Stopping

def limit (g k : ℕ) : ℝ := if g = k then η else 1

structure Pair (X : Set ℝ) (h : ℝ) (f b : Prop) (s t tb : Row) : Prop where
  front : Front s.P (t.target tb) h
  low : ¬f → Fixed s (t.target tb) ρ
  high : Fixed s (t.target tb) h
  back : ¬b → Back X s.P (t.target tb) (s.T-s.A) ρ h

structure RawRows (X : Set ℝ) (E : Ends) {n : ℕ} (a b : Label) (g : ℕ)
    (r l : Fin n → Row) : Prop where
  validR : ∀ i, (r i).Valid X
  validL : ∀ i, (l i).Valid X
  budget : ∀ i, (r i).T + (l i).T ≤ 2*T₀
  left : ∀ i, i.val = 0 →
    EndRow E a (l i) ∧ Incoming X E a ((r i).target (l i))
  right : ∀ i, i.val + 1 = n →
    EndRow E b (r i) ∧ Incoming X E b ((l i).target (r i))
  next : ∀ i j, i.val + 1 = j.val →
    Pair X (limit g j.val) (i.val = 0 ∧ Small a) (j.val + 1 = n ∧ Small b)
      (r i) (r j) (l j) ∧
    Pair X (limit g j.val) (j.val + 1 = n ∧ Small b) (i.val = 0 ∧ Small a)
      (l j) (l i) (r i)
  repeats : n = 62 → ∀ i j : Fin n, i.val = 30 → j.val = 31 → r i = r j ∧ l i = l j

variable {X : Set ℝ} {E : Ends} {n g : ℕ} {a b : Label}
  {s t tb : Row} {h κ c p q : ℝ} {f d : Prop} {r l : Fin n → Row}

theorem Pair.tests (u : Pair X h f d s t tb)
    (hs : s.Valid X) (ht : t.Valid X) (hb : tb.Valid X) (hh : h ≤ 1)
    (hp : p ∈ Icc ρ 1) (hq : q ∈ Icc ρ 1) (hone : p = 1 ∨ q = 1)
    (hmin : min p q ≤ h) (hf : f → p = 1) (hd : d → q = 1) :
    First s.ray t.ray tb.ray p q ∧ Slide s.ray t.ray tb.ray p q := by
  by_cases he : q = 1
  · subst q
    rw [min_eq_left hp.2] at hmin
    by_cases hforced : f
    · have eq := hf hforced
      have eq' : p = h := le_antisymm hmin (hh.trans_eq eq.symm)
      have forward : Forward s (t.target tb) h h := ⟨u.high,u.high,u.front⟩
      exact forward.tests hs ht hb (hp.1.trans hmin) hh ⟨eq'.ge,hmin⟩
    · have forward : Forward s (t.target tb) ρ h := ⟨u.low hforced,u.high,u.front⟩
      exact forward.tests hs ht hb le_rfl hh ⟨hp.1,hmin⟩
  · have he' := hone.resolve_right he
    subst p
    rw [min_eq_right hq.2] at hmin
    exact (u.back (mt hd he)).tests hs hb rho_pos.le hh ⟨hq.1,hmin⟩ (rho_pos.trans_le hq.1)

theorem Pair.scaled (u : Pair X h f d s t tb) (hκ : 1 ≤ κ)
    (hs : s.Valid X) (ht : t.Valid X) (hb : tb.Valid X) (hh : h ≤ 1)
    (hp : p ∈ Icc ρ 1) (hq : q ∈ Icc ρ 1) (hone : p = 1 ∨ q = 1)
    (hmin : min p q ≤ h) (hf : f → p = 1) (hd : d → q = 1) :
    First (scaleRay κ s.ray) (scaleRay κ t.ray) (scaleRay κ tb.ray) p q ∧
    Slide (scaleRay κ s.ray) (scaleRay κ t.ray) (scaleRay κ tb.ray) p q := by
  obtain ⟨h₁,h₂⟩ := u.tests hs ht hb hh hp hq hone hmin hf hd
  exact ⟨scale_first hκ (hs.good hp) ht.good_one (hb.good hq) h₁,
    scale_slide hκ ht.good_one (hb.good hq) h₂⟩

private theorem scale_end (hκ : 1 ≤ κ) (he : EndValid E X)
    (ht : t.Valid X) (hb : tb.Valid X)
    (h : EndRow E a tb ∧ Incoming X E a (t.target tb)) :
    Outward (scaleEnds κ (liftEnds E)) a (scaleRay κ tb.ray) ∧
    Entry (scaleEnds κ (liftEnds E)) a (scaleRay κ t.ray) (scaleRay κ tb.ray) := by
  have ho := h.1.outward hb
  exact ⟨scale_outward hκ hb.good_one ho,
    scale_entry hκ ht.good_one hb.good_one ho (h.2.entry he ht hb)⟩

/-- The physical list with the scaled prices is a table witness.
Here and throughout the reversal acts on rays at the same site. -/
theorem RawRows.scaled (u : RawRows X E a b g r l) (he : EndValid E X)
    (hκ : 1 ≤ κ) (hc : κ*T₀ ≤ Real.pi*c) :
    TableRows (scaleEnds κ (liftEnds E)) c a b g
      (fun i => scaleRay κ (r i).ray) (fun i => scaleRay κ (l i).ray) ∧
    Repeats (fun i => scaleRay κ (r i).ray) (fun i => scaleRay κ (l i).ray) := by
  constructor
  · refine ⟨fun i _ hp => scale_good hκ ((u.validR i).good hp),
      fun i _ hp => scale_good hκ ((u.validL i).good hp),
      fun i => scale_slope hκ (u.validR i).slope rfl,
      fun i => scale_slope hκ (u.validL i).slope rfl,
      fun i => scale_budget hκ hc (u.budget i),
      fun i hi => scale_end hκ he (u.validR i) (u.validL i) (u.left i hi),
      fun i hi => scale_end hκ he (u.validL i) (u.validR i) (u.right i hi),?_⟩
    intro i j hij p q hpq
    obtain ⟨fwd,rev⟩ := u.next i j hij
    have hh : limit g j.val ≤ 1 := by
      unfold limit
      split
      · exact eta_lt_one.le
      · exact le_rfl
    have hm : min p q ≤ limit g j.val := by
      unfold limit
      split
      · exact hpq.marked ‹g = j.val›
      · exact (min_le_left _ _).trans hpq.left.2
    have hf (h : i.val = 0 ∧ Small a) := hpq.first h.1 h.2
    have hb (h : j.val + 1 = n ∧ Small b) := hpq.last h.1 h.2
    obtain ⟨h₁,h₂⟩ := fwd.scaled hκ (u.validR i) (u.validR j) (u.validL j)
      hh hpq.left hpq.right hpq.one hm hf hb
    exact ⟨h₁,h₂,rev.scaled hκ (u.validL j) (u.validL i) (u.validR i)
      hh hpq.right hpq.left hpq.one.symm (by rwa [min_comm]) hb hf⟩
  · intro hn i j hi hj
    obtain ⟨hr,hl⟩ := u.repeats hn i j hi hj
    simp only [hr,hl,and_self]

end WeightedHilbert.Tab
