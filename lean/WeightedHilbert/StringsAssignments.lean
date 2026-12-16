import WeightedHilbert.StringsJoin

/-!
# From the two string certificates to all assignments

This concludes Section 7. An attaining distance in an ordered configuration
is a consecutive gap. Thus one incident ratio at each site is one. Closure of
the gaps implies that one ratio on every edge is also one. These are the two
separate geometric facts used in the normalized decomposition.
-/
noncomputable section
open Set
namespace WeightedHilbert.Strings
open Stopping

variable {n : ℕ} {x b : Fin n → ℝ}

/-- Ratio at the gap to the right, with value one on the empty ray. -/
def forward (x b : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.val + 1 < n then b i / (x ⟨i.val+1,h⟩ - x i) else 1

/-- Ratio at the gap to the left, with value one on the empty ray. -/
def backward (x b : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : 0 < i.val then b i / (x i - x ⟨i.val-1,by omega⟩) else 1

theorem forward_end {i : Fin n} (hi : i.val + 1 = n) :
    forward x b i = 1 := by simp [forward,hi]

theorem backward_end {i : Fin n} (hi : i.val = 0) :
    backward x b i = 1 := by simp [backward,hi]

theorem forward_eq {i j : Fin n} (hij : i.val+1 = j.val) :
    forward x b i = b i / (x j - x i) := by
  have h : i.val+1 < n := by omega
  have e : (⟨i.val+1,h⟩ : Fin n) = j := Fin.ext hij
  rw [forward,dif_pos h,e]

theorem backward_eq {i j : Fin n} (hij : i.val+1 = j.val) :
    backward x b j = b j / (x j - x i) := by
  have h : 0 < j.val := by omega
  have e : (⟨j.val-1,by omega⟩ : Fin n) = i := Fin.ext (by change j.val-1 = i.val; omega)
  rw [backward,dif_pos h,e]

private theorem ratio_range (hx : StrictMono x) (hb : Nearest x b)
    {i j : Fin n} (hij : i.val+1 = j.val) :
    forward x b i ∈ Ioc (0 : ℝ) 1 ∧ backward x b j ∈ Ioc (0 : ℝ) 1 := by
  have hlt : i < j := by omega
  have hd := sub_pos.mpr (hx hlt)
  have hi := hb.sep i j hlt.ne
  have hj := hb.sep j i hlt.ne'
  rw [abs_sub_comm,abs_of_pos hd] at hi
  rw [abs_of_pos hd] at hj
  rw [forward_eq hij,backward_eq hij]
  exact ⟨⟨div_pos (hb.pos i) hd,(div_le_one hd).mpr hi⟩,
    div_pos (hb.pos j) hd,(div_le_one hd).mpr hj⟩

private theorem incident_one (hx : StrictMono x) (hb : Nearest x b) (i : Fin n) :
    forward x b i = 1 ∨ backward x b i = 1 := by
  obtain ⟨j,hne,he⟩ := hb.attains i
  rcases hne.lt_or_gt with hlt|hlt
  · left
    let k : Fin n := ⟨i.val+1,by omega⟩
    have hk : i.val + 1 = k.val := rfl
    have hik : i < k := by omega
    have hkj : k ≤ j := by omega
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (hx hlt))] at he
    have hi := hb.sep i k hik.ne
    have hd := sub_pos.mpr (hx hik)
    rw [abs_sub_comm,abs_of_pos hd] at hi
    rw [forward_eq hk,div_eq_iff hd.ne',one_mul]
    exact le_antisymm hi ((sub_le_sub_right (hx.monotone hkj) (x i)).trans_eq he)
  · right
    let k : Fin n := ⟨i.val-1,by omega⟩
    have hk : k.val + 1 = i.val := by dsimp [k]; omega
    have hki : k < i := by omega
    have hjk : j ≤ k := by omega
    rw [abs_of_pos (sub_pos.mpr (hx hlt))] at he
    have hi := hb.sep i k hki.ne'
    have hd := sub_pos.mpr (hx hki)
    rw [abs_of_pos hd] at hi
    rw [backward_eq hk,div_eq_iff hd.ne',one_mul]
    exact le_antisymm hi ((sub_le_sub_left (hx.monotone hjk) (x i)).trans_eq he)

theorem ratios (hx : StrictMono x) (hb : Nearest x b) (hclosed : ClosedGaps n x b) :
    Ratios 0 0 (forward x b) (backward x b) := by
  constructor
  · intro i
    by_cases hi : i.val + 1 = n
    · rw [forward_end hi]
      exact ⟨zero_lt_one, le_rfl⟩
    let j : Fin n := ⟨i.val+1,by omega⟩
    exact (ratio_range hx hb (i := i) (j := j) rfl).1
  · intro j
    by_cases hj : j.val = 0
    · rw [backward_end hj]
      exact ⟨zero_lt_one,le_rfl⟩
    let i : Fin n := ⟨j.val-1,by omega⟩
    have hij : i.val+1 = j.val := by dsimp [i]; omega
    exact (ratio_range hx hb hij).2
  · exact incident_one hx hb
  · intro i j hij
    rw [forward_eq hij,backward_eq hij,hclosed i j hij]
    rcases le_total (b i) (b j) with hi|hj
    · exact Or.inr (by rw [max_eq_right hi,div_self (hb.pos j).ne'])
    · exact Or.inl (by rw [max_eq_left hj,div_self (hb.pos i).ne'])
  · exact fun _ _ hs => absurd hs (by unfold Small; decide)
  · exact fun _ _ hs => absurd hs (by unfold Small; decide)

/-- The regular and tabulated families with common end data give
the assignments for every ordered configuration with closed gaps. -/
theorem assignments {E : Ends} {D c : ℝ} (common : Common E D)
    (reg : RegularCertificate E c) (tab : TableCertificate E c) : Assignments c := by
  intro n x b hx hb hclosed
  by_cases hn : 1 ≤ n
  · obtain ⟨r,l,h⟩ := solvable reg tab n hn _ _ _ _ (ratios hx hb hclosed)
    refine ⟨r,l,forward x b,backward x b,h.goodR,h.goodL,h.budget,?_,?_,?_⟩
    · exact fun i hi => ⟨forward_end hi,(h.right i hi).1.end_cost common⟩
    · exact fun i hi => ⟨backward_end hi,(h.left i hi).1.end_cost common⟩
    · exact fun i j hij => ⟨forward_eq hij,backward_eq hij,h.next i j hij⟩
  · have hn0 : n = 0 := by omega
    subst n
    exact ⟨Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,
      fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,
      fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩

end WeightedHilbert.Strings
