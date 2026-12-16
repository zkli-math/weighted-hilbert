import WeightedHilbert.RateTravelPosition
import WeightedHilbert.RateTravelInduction

/-!
# Assigning both entrance tests to each marked string

The extra receiving price occurs at the first site on a rightward
passage, and at the last site on a leftward passage. It is attached
only to an incoming comparison. Internal comparisons continue to use
the original rays.
-/
noncomputable section
namespace WeightedHilbert.RateTravel
open Stopping Strings Set
open scoped Classical

variable {n m k : ℕ} {a d : Label} {b : Fin n → ℝ} {e : Fin m → Fin n}
  {p q : Fin m → ℝ} {E : Ends} {c δ : ℝ} {r l : Fin m → Ray}

def entranceR (b : Fin n → ℝ) (δ : ℝ) (i : Fin n) :=
  if ToLeft b i ∧ ActiveBlock b i then δ else 0

def entranceL (b : Fin n → ℝ) (δ : ℝ) (i : Fin n) :=
  if ToRight b i ∧ ActiveBlock b i then δ else 0

structure Ready (E : Ends) (c δ : ℝ) (b : Fin n → ℝ) (e : Fin m → Fin n)
    (a d : Label) (p q : Fin m → ℝ) (r l : Fin m → Ray) : Prop
    extends Linked E c a d p q r l where
  first : ∀ i : Fin m, i.val = 0 →
    Entry E a (raise (r i) (entranceR b δ (e i))) (l i)
  last : ∀ i : Fin m, i.val+1 = m →
    Entry E d (raise (l i) (entranceL b δ (e i))) (r i)
  extra : Both p q r l (entranceR b δ ∘ e) (entranceL b δ ∘ e)

theorem Position.plain (hb : ∀ i, 0 < b i) (pl : Position b e a d p q)
    (hs : Above ρ p q) (h : Linked E c a d p q r l) :
    Both p q r l (entranceR b δ ∘ e) (entranceL b δ ∘ e) := by
  intro i j hij
  obtain ⟨h₁,h₂⟩ := pl.internal hb hs hij
  simp only [Function.comp_apply,entranceR,entranceL,h₁,h₂,false_and,if_false,raise_zero]
  exact h.next i j hij

theorem uncut (hδ : 0 ≤ δ) (hb : ∀ i, 0 < b i)
    (reg : Enhanced E c δ) (tab : TableCertificate E c)
    (hn : 1 ≤ m) (hr : Ratios a d p q) (pl : Position b e a d p q) (hs : Above ρ p q) :
    ∃ r l, Ready E c δ b e a d p q r l := by
  by_cases h : ∃ i, ActiveBlock b (e i)
  · obtain ⟨i,hi⟩ := h
    obtain ⟨⟨rfl,rfl,hk,hk'⟩,high⟩ := pl.marked hb hs hi
    obtain ⟨r,rows,entry⟩ := reg m hk hk'
    have linked := rows.linked hr high
    have h₁ : 1 ∈ Icc η (1 : ℝ) := ⟨eta_lt_one.le,le_rfl⟩
    have receive (i : Fin m) (h : i.val = 0) :
        Entry E 0 (raise (r i) δ) (r i.rev) :=
      (entry i h).entry (raise_good (rows.good i _ h₁) hδ) (rows.good i.rev _ h₁)
    refine ⟨_,_,linked,?_,?_,pl.plain hb hs linked⟩
    · intro j hj
      unfold entranceR
      split
      · exact receive j hj
      · rw [raise_zero]; exact (linked.left _ hj).2
    · intro j hj
      unfold entranceL
      split
      · have h := receive j.rev (by rw [Fin.val_rev]; omega)
        rwa [Fin.rev_rev] at h
      · rw [raise_zero]; exact (linked.right _ hj).2
  · obtain ⟨r,l,linked⟩ := solve_string reg.basic tab hn hr hs
    have none : ∀ i, ¬ ActiveBlock b (e i) := not_exists.mp h
    refine ⟨_,_,linked,?_,?_,pl.plain hb hs linked⟩
    · intro j hj
      simp only [entranceR,none j,and_false,if_false,raise_zero]
      exact (linked.left _ hj).2
    · intro j hj
      simp only [entranceL,none j,and_false,if_false,raise_zero]
      exact (linked.right _ hj).2

theorem Ready.append (hk : 0 < k) (hm : 0 < m) {p q : Fin (k+m) → ℝ}
    {e : Fin (k+m) → Fin n} {s t : Label}
    {r₁ l₁ : Fin k → Ray} {r₂ l₂ : Fin m → Ray}
    (h₁ : Ready E c δ b (e ∘ Fin.castAdd m) a s (p ∘ Fin.castAdd m) (q ∘ Fin.castAdd m) r₁ l₁)
    (h₂ : Ready E c δ b (e ∘ Fin.natAdd k) t d (p ∘ Fin.natAdd k) (q ∘ Fin.natAdd k) r₂ l₂)
    (cut : JoinAt k s t p q) :
    Ready E c δ b e a d p q (Fin.append r₁ r₂) (Fin.append l₁ l₂) := by
  refine ⟨h₁.toLinked.append hk hm h₂.toLinked cut,?_,?_,?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left,Fin.append_left]; exact h₁.first i
    | right i => rw [Fin.coe_natAdd]; intro hi; omega
  · intro i
    induction i using Fin.addCases with
    | left i => rw [Fin.coe_castAdd]; intro hi; omega
    | right i =>
      rw [Fin.coe_natAdd,Fin.append_right,Fin.append_right]
      intro hi
      exact h₂.last i (by omega)
  intro i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      exact h₁.extra i j
    | right j =>
      intro hij
      rw [Fin.coe_castAdd,Fin.coe_natAdd] at hij
      have hi : i.val + 1 = k := by omega
      have hj : j.val = 0 := by omega
      have hc := cut (Fin.castAdd m i) (Fin.natAdd k j) hi (by rw [Fin.coe_natAdd,hj,add_zero])
      have fr := cross_tests hc (h₁.goodR i) (h₁.slopeR i) (h₁.right i hi).1 (h₂.first j hj)
      have fl := cross_tests hc.symm (h₂.goodL j) (h₂.slopeL j) (h₂.left j hj).1 (h₁.last i hi)
      simp only [Fin.append_left,Fin.append_right]
      exact ⟨fr.1,fr.2,fl⟩
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.coe_natAdd,Fin.coe_castAdd]
      intro hij
      omega
    | right j =>
      simp only [Fin.coe_natAdd,Fin.append_right]
      intro hij
      exact h₂.extra i j (by omega)

def Feasible (E : Ends) (c δ : ℝ) (b : Fin n → ℝ) (m : ℕ) : Prop :=
  ∀ a d (p q : Fin m → ℝ) (e : Fin m → Fin n), Ratios a d p q → Position b e a d p q →
    ∃ r l, Ready E c δ b e a d p q r l

private theorem feasible_cut {h : ℕ} {p q : Fin h → ℝ} {e : Fin h → Fin n} {s t : Label}
    (hb : ∀ i, 0 < b i) (hlen : k+m = h) (hk : 0 < k) (hm : 0 < m)
    (hs₁ : Feasible E c δ b k) (hs₂ : Feasible E c δ b m)
    (hr : Ratios a d p q) (pl : Position b e a d p q) (cut : JoinAt k s t p q)
    (strict : ∀ i j : Fin h, i.val+1 = k → j.val = k →
      (s = 0 → q j < σ) ∧ (t = 0 → p i < σ)) :
    ∃ r l, Ready E c δ b e a d p q r l := by
  subst h
  let i : Fin (k+m) := ⟨k-1,by omega⟩
  let j : Fin (k+m) := ⟨k,by omega⟩
  have hi : i.val+1 = k := by dsimp [i]; omega
  have hj : j.val = k := rfl
  have hr₁ : Ratios a s (p ∘ Fin.castAdd m) (q ∘ Fin.castAdd m) := by
    refine ⟨fun x => hr.right _,fun x => hr.left _,fun x => hr.site _,
      fun x y hxy => hr.edge _ _ hxy,fun x hx => hr.first _ hx,?_⟩
    intro x hx
    exact (cut (Fin.castAdd m x) j hx hj).small_ne
  have hr₂ : Ratios t d (p ∘ Fin.natAdd k) (q ∘ Fin.natAdd k) := by
    refine ⟨fun x => hr.right _,fun x => hr.left _,fun x => hr.site _,?_,?_,?_⟩
    · intro x y hxy
      exact hr.edge (Fin.natAdd k x) (Fin.natAdd k y) (by
        rw [Fin.coe_natAdd,Fin.coe_natAdd]; omega)
    · intro x hx
      exact (cut i (Fin.natAdd k x) hi (by rw [Fin.coe_natAdd,hx,add_zero])).symm.small_ne
    · intro x hx
      exact hr.last (Fin.natAdd k x) (by rw [Fin.coe_natAdd]; omega)
  obtain ⟨pl₁,pl₂⟩ := pl.split hb hk hm cut strict
  obtain ⟨r₁,l₁,h₁⟩ := hs₁ _ _ _ _ _ hr₁ pl₁
  obtain ⟨r₂,l₂,h₂⟩ := hs₂ _ _ _ _ _ hr₂ pl₂
  exact ⟨_,_,h₁.append hk hm h₂ cut⟩

theorem feasible (hδ : 0 ≤ δ) (hb : ∀ i, 0 < b i)
    (reg : Enhanced E c δ) (tab : TableCertificate E c)
    (m : ℕ) (hm : 1 ≤ m) : Feasible E c δ b m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a d p q e hr pl
    by_cases h : ∃ i j : Fin m, i.val + 1 = j.val ∧ min (p i) (q j) < ρ
    · obtain ⟨i,j,hij,hcut⟩ := h
      obtain ⟨s,t,hst,hs,ht⟩ := cut_labels (hr.right i) (hr.left j) (hr.edge i j hij) hcut
      refine feasible_cut hb (k := j.val) (m := m-j.val) (s := s) (t := t)
        (by omega) (by omega) (by omega) (ih _ j.isLt (by omega))
        (ih _ (by omega) (by omega)) hr pl ?_ ?_
      · intro x y hx hy
        have ex : x = i := Fin.ext (by omega)
        have ey : y = j := Fin.ext hy
        rwa [ex,ey]
      · intro x y hx hy
        have ex : x = i := Fin.ext (by omega)
        have ey : y = j := Fin.ext hy
        rw [ex,ey]
        exact ⟨hs,ht⟩
    · exact uncut hδ hb reg tab hm hr pl
        (fun i j hij => le_of_not_gt (fun hcut => h ⟨i,j,hij,hcut⟩))

/-- Label two at both free ends ensures that an actual marked string
has an exterior gap at each end. -/
theorem extra_tests (hδ : 0 ≤ δ) (hM : 0 ≤ E.M 2)
    (reg : Enhanced E c δ) (tab : TableCertificate E c)
    {x : Fin n → ℝ} (hn : 1 ≤ n) (hx : StrictMono x) (hb : Nearest x b)
    (hc : ClosedGaps n x b) :
    ∃ r l p q, Tests x b c r l p q ∧ Both p q r l (entranceR b δ) (entranceL b δ) := by
  have hr := ratios hx hb hc
  have hg : Ratios 2 2 (forward x b) (backward x b) :=
    ⟨hr.right,hr.left,hr.site,hr.edge,fun _ _ hs => absurd hs (by unfold Strings.Small; decide),
      fun _ _ hs => absurd hs (by unfold Strings.Small; decide)⟩
  obtain ⟨r,l,h⟩ := feasible hδ hb.pos reg tab n hn 2 2 _ _ id hg (Position.full hc)
  refine ⟨r,l,forward x b,backward x b,⟨h.goodR,h.goodL,h.budget,?_,?_,?_⟩,h.extra⟩
  · intro i hi
    exact ⟨forward_end hi,sub_nonneg.mp (hM.trans (h.right i hi).1.reserve)⟩
  · intro i hi
    exact ⟨backward_end hi,sub_nonneg.mp (hM.trans (h.left i hi).1.reserve)⟩
  · exact fun i j hij => ⟨forward_eq hij,backward_eq hij,h.next i j hij⟩

end WeightedHilbert.RateTravel
