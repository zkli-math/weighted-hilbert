import WeightedHilbert.Strings

/-!
# Repetition of the two central rows

The projection onto the 62-site list inserts copies of row 31 in
one-based numbering. Every new pair therefore uses either an unchanged
edge or the original edge between the equal middle rows.
-/
noncomputable section
namespace WeightedHilbert.Strings
open Stopping

variable {E : Ends} {c : ℝ} {a b : Label} {n : ℕ}

/-- Project a longer list onto a 62-site template, keeping the first
31 and the last 31 sites fixed relative to the respective ends. -/
def project (hn : 62 ≤ n) (i : Fin n) : Fin 62 :=
  ⟨max (min i.val 30) (i.val + 62 - n), by omega⟩

theorem project_first (hn : 62 ≤ n) (i : Fin n) :
    (project hn i).val = 0 ↔ i.val = 0 := by
  simp only [project]
  omega

theorem project_last (hn : 62 ≤ n) (i : Fin n) :
    (project hn i).val + 1 = 62 ↔ i.val + 1 = n := by
  simp only [project]
  omega

theorem project_pair (hn : 62 ≤ n) {i j : Fin n} (hij : i.val + 1 = j.val) :
    (project hn i).val + 1 = (project hn j).val ∨
      ((project hn i).val = 30 ∧ (project hn j).val = 30) := by
  simp only [project]
  omega

/-- Repetition neither weakens end tests nor generates any new pair test. -/
theorem TableRows.repeat {r l : Fin 62 → Ray} (ht : TableRows E c a b 0 r l)
    (hr : Repeats r l) (hn : 62 ≤ n) :
    TableRows E c a b 0 (r ∘ project hn) (l ∘ project hn) := by
  refine ⟨fun i => ht.goodR _, fun i => ht.goodL _, fun i => ht.slopeR _,
    fun i => ht.slopeL _, fun i => ht.budget _, ?_, ?_, ?_⟩
  · exact fun i hi => ht.left _ ((project_first hn i).mpr hi)
  · exact fun i hi => ht.right _ ((project_last hn i).mpr hi)
  intro i j hij p q h
  rcases project_pair hn hij with hadj|⟨hi,hj⟩
  · exact ht.next _ _ hadj p q
      ⟨h.left,h.right,h.one,fun he => by omega,
        fun he => h.first ((project_first hn i).mp he),
        fun he => h.last ((project_last hn j).mp he)⟩
  · let k : Fin 62 := ⟨31,by decide⟩
    have hk : k.val = 31 := rfl
    obtain ⟨er,el⟩ := hr rfl (project hn j) k hj hk
    simp only [Function.comp_apply,er,el]
    exact ht.next (project hn i) k (by omega) p q
      ⟨h.left,h.right,h.one,fun he => by omega,fun he => by omega,fun he => by omega⟩

/-- The finite obligation supplies rows at all positive lengths allowed
by the labels and the mark. -/
theorem TableCertificate.extend (tab : TableCertificate E c) (hn : 1 ≤ n)
    (hs : n = 1 → ¬(Small a ∧ Small b)) {g : ℕ} (hg : ValidMark n a b g) :
    ∃ r l : Fin n → Ray, TableRows E c a b g r l := by
  by_cases h : n ≤ 62
  · obtain ⟨r,l,t,_⟩ := tab n a b g hn h hs hg
    exact ⟨r,l,t⟩
  have hh : 62 ≤ n := by omega
  have hg0 : g = 0 := by
    rcases hg with ⟨⟨_,_,_,hu⟩,_,_⟩|⟨_,e⟩
    · omega
    · exact e
  subst g
  have hc : ¬Candidate 62 a b := by
    rintro ⟨_,_,_,hbad⟩
    omega
  obtain ⟨r,l,t,hr⟩ := tab 62 a b 0 (by decide) le_rfl (by simp) (Or.inr ⟨hc,rfl⟩)
  exact ⟨_,_,t.repeat hr hh⟩

end WeightedHilbert.Strings
