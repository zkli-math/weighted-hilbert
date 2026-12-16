import WeightedHilbert.StringsEntry
import WeightedHilbert.StringsRepeat

/-!
# Selecting the rows on a single string

The normalized input includes the two external ratios. At each site
at least one incident ratio equals one. At an odd end the external
ratio is strictly smaller. These conditions explain both restrictions
on the table for odd labels.
-/
noncomputable section
open Set
namespace WeightedHilbert.Strings
open Stopping

/-- Normalized geometry of any block, including its two external ratios. -/
structure Ratios {n : ℕ} (a b : Label) (p q : Fin n → ℝ) : Prop where
  right : ∀ i, p i ∈ Ioc (0 : ℝ) 1
  left : ∀ i, q i ∈ Ioc (0 : ℝ) 1
  site : ∀ i, p i = 1 ∨ q i = 1
  edge : ∀ i j : Fin n, i.val + 1 = j.val → p i = 1 ∨ q j = 1
  first : ∀ i : Fin n, i.val = 0 → Small a → q i ≠ 1
  last : ∀ i : Fin n, i.val + 1 = n → Small b → p i ≠ 1

def Above {n : ℕ} (d : ℝ) (p q : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, i.val + 1 = j.val → d ≤ min (p i) (q j)

/-- A complete solution for the actual ratios of a block, with its two
ends ready to join the neighbouring blocks. -/
structure Linked (E : Ends) (c : ℝ) {n : ℕ} (a b : Label)
    (p q : Fin n → ℝ) (r l : Fin n → Ray) : Prop where
  goodR : ∀ i, Good (r i) (p i)
  goodL : ∀ i, Good (l i) (q i)
  slopeR : ∀ i, Slope (r i)
  slopeL : ∀ i, Slope (l i)
  budget : ∀ i, (r i).T + (l i).T ≤ 2 * Real.pi * c
  left : ∀ i : Fin n, i.val = 0 → Outward E a (l i) ∧ Entry E a (r i) (l i)
  right : ∀ i : Fin n, i.val + 1 = n → Outward E b (r i) ∧ Entry E b (l i) (r i)
  next : ∀ i j : Fin n, i.val + 1 = j.val →
    First (r i) (r j) (l j) (p i) (q j) ∧ Tail (r i) (r j) (l j) (p i) (q j) ∧
    First (l j) (l i) (r i) (q j) (p i) ∧ Tail (l j) (l i) (r i) (q j) (p i)

variable {a b : Label} {n : ℕ} {p q : Fin n → ℝ} {r l : Fin n → Ray} {E : Ends} {c : ℝ}

theorem Ratios.singleton (h : Ratios a b p q) (hn : n = 1) : ¬(Small a ∧ Small b) := by
  let i : Fin n := ⟨0,by omega⟩
  rintro ⟨ha,hb⟩
  exact (h.site i).elim (h.last i hn.symm hb) (h.first i rfl ha)

theorem Ratios.first_internal (h : Ratios a b p q) (i : Fin n) (hi : i.val = 0)
    (hs : Small a) : p i = 1 := (h.site i).resolve_right (h.first i hi hs)

theorem Ratios.last_internal (h : Ratios a b p q) (i : Fin n) (hi : i.val + 1 = n)
    (hs : Small b) : q i = 1 := (h.site i).resolve_left (h.last i hi hs)

theorem Above.ranges {d : ℝ} (h : Above d p q) (hr : Ratios a b p q)
    {i j : Fin n} (hij : i.val + 1 = j.val) :
    p i ∈ Icc d 1 ∧ q j ∈ Icc d 1 := by
  obtain ⟨hi,hj⟩ := le_min_iff.mp (h i j hij)
  exact ⟨⟨hi,(hr.right i).2⟩,hj,(hr.left j).2⟩

/-- The same transition from uniform row data to actual tests applies to
both the regular and tabulated constructions. -/
private theorem realize {d : ℝ} (hd : d ≤ 1) (hr : Ratios a b p q) (hs : Above d p q)
    (goodR : ∀ i z, z ∈ Icc d 1 → Good (r i) z)
    (goodL : ∀ i z, z ∈ Icc d 1 → Good (l i) z)
    (slopeR : ∀ i, Slope (r i)) (slopeL : ∀ i, Slope (l i))
    (budget : ∀ i, (r i).T + (l i).T ≤ 2 * Real.pi * c)
    (left : ∀ i : Fin n, i.val = 0 → Outward E a (l i) ∧ Entry E a (r i) (l i))
    (right : ∀ i : Fin n, i.val + 1 = n → Outward E b (r i) ∧ Entry E b (l i) (r i))
    (next : ∀ i j : Fin n, i.val + 1 = j.val →
      First (r i) (r j) (l j) (p i) (q j) ∧ Slide (r i) (r j) (l j) (p i) (q j) ∧
      First (l j) (l i) (r i) (q j) (p i) ∧ Slide (l j) (l i) (r i) (q j) (p i)) :
    Linked E c a b p q r l := by
  have gr (i : Fin n) : Good (r i) (p i) := by
    by_cases hi : i.val + 1 = n
    · exact (right i hi).1.good (goodR i 1 ⟨hd,le_rfl⟩) (hr.right i)
    let j : Fin n := ⟨i.val+1,by omega⟩
    exact goodR i _ (hs.ranges hr (i := i) (j := j) rfl).1
  have gl (j : Fin n) : Good (l j) (q j) := by
    by_cases hj : j.val = 0
    · exact (left j hj).1.good (goodL j 1 ⟨hd,le_rfl⟩) (hr.left j)
    let i : Fin n := ⟨j.val-1,by omega⟩
    have hij : i.val + 1 = j.val := by dsimp [i]; omega
    exact goodL j _ (hs.ranges hr hij).2
  refine ⟨gr,gl,slopeR,slopeL,budget,left,right,?_⟩
  intro i j hij
  obtain ⟨fr,sr,fl,sl⟩ := next i j hij
  exact ⟨fr,slide_tail (gr i) (slopeR i) sr,fl,slide_tail (gl j) (slopeL j) sl⟩

theorem RegularRows.linked (rows : RegularRows E c r)
    (hr : Ratios 0 0 p q) (hs : Above η p q) :
    Linked E c 0 0 p q r (fun i => r i.rev) := by
  have h1 : 1 ∈ Icc η (1 : ℝ) := ⟨eta_lt_one.le,le_rfl⟩
  refine realize eta_lt_one.le hr hs rows.good (fun i => rows.good i.rev)
    rows.slope (fun i => rows.slope i.rev) rows.budget ?_ ?_ ?_
  · intro i hi
    have hl : i.rev.val+1 = n := by rw [Fin.val_rev]; omega
    exact ⟨rows.last i.rev hl,
      (rows.entry i hi).entry (rows.good i _ h1) (rows.good i.rev _ h1)⟩
  · intro i hi
    have hf : i.rev.val = 0 := by rw [Fin.val_rev]; omega
    have he := rows.entry i.rev hf
    rw [Fin.rev_rev] at he
    exact ⟨rows.last i hi,he.entry (rows.good i.rev _ h1) (rows.good i _ h1)⟩
  intro i j hij
  obtain ⟨hp,hq⟩ := hs.ranges hr hij
  have hadj : j.rev.val + 1 = i.rev.val := by rw [Fin.val_rev,Fin.val_rev]; omega
  have hf := rows.next i j hij _ _ hp hq
  have hb := rows.next j.rev i.rev hadj _ _ hq hp
  rw [Fin.rev_rev] at hb
  exact ⟨hf.1,hf.2,hb⟩

theorem TableRows.linked {g : ℕ} (rows : TableRows E c a b g r l)
    (hr : Ratios a b p q) (hs : Above ρ p q)
    (hm : ∀ i j : Fin n, i.val + 1 = j.val → g = j.val → min (p i) (q j) ≤ η) :
    Linked E c a b p q r l := by
  refine realize rho_lt_one.le hr hs rows.goodR rows.goodL rows.slopeR rows.slopeL
    rows.budget rows.left rows.right ?_
  intro i j hij
  obtain ⟨hp,hq⟩ := hs.ranges hr hij
  exact rows.next i j hij _ _
    ⟨hp,hq,hr.edge i j hij,hm i j hij,hr.first_internal i,hr.last_internal j⟩

/-- If there are no cuts, choose either a regular list or a table list.
For a candidate that fails regularity it suffices to mark one offending gap. -/
theorem solve_string (reg : RegularCertificate E c) (tab : TableCertificate E c)
    (hn : 1 ≤ n) (hr : Ratios a b p q) (hs : Above ρ p q) :
    ∃ r l, Linked E c a b p q r l := by
  by_cases cand : Candidate n a b
  · by_cases mark : ∃ i j : Fin n, i.val+1 = j.val ∧ min (p i) (q j) ≤ η
    · obtain ⟨i,j,hij,hbad⟩ := mark
      have valid : ValidMark n a b j.val := Or.inl ⟨cand,by omega,j.isLt⟩
      obtain ⟨r,l,rows⟩ := tab.extend hn hr.singleton valid
      refine ⟨r,l,rows.linked hr hs ?_⟩
      intro i' j' hij' hg
      have ei : i' = i := Fin.ext (by omega)
      have ej : j' = j := Fin.ext hg.symm
      rwa [ei,ej]
    rcases cand with ⟨rfl,rfl,hlo,hhi⟩
    have high : Above η p q := by
      intro i j hij
      exact le_of_not_ge (fun h => mark ⟨i,j,hij,h⟩)
    obtain ⟨r,rows⟩ := reg n hlo hhi
    exact ⟨_,_,rows.linked hr high⟩
  · obtain ⟨r,l,rows⟩ := tab.extend hn hr.singleton (g := 0) (Or.inr ⟨cand,rfl⟩)
    exact ⟨_,_,rows.linked hr hs (fun i j hij hg => by omega)⟩

end WeightedHilbert.Strings
