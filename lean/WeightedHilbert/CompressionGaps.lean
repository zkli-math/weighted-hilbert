import WeightedHilbert.CompressionShift

/-!
# Closing the consecutive gaps

In an ordered finite configuration, moving every site after a gap to
the left shortens pairwise distances. If the new gap has size at least
the larger adjacent radius, all distances still dominate the prescribed
radii. In particular every formerly attaining distance still attains.
-/
noncomputable section
namespace WeightedHilbert.Compression

variable {n : ℕ} {x b m : Fin n → ℝ}

theorem max_le_gap (hx : StrictMono x) (hb : Admissible x b)
    {i j : Fin n} (hij : i < j) : max (b i) (b j) ≤ x j - x i := by
  have hi := hb.sep i j hij.ne
  have hj := hb.sep j i hij.ne'
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hx hij))] at hi
  rw [abs_of_pos (sub_pos.mpr (hx hij))] at hj
  exact max_le hi hj

private theorem nearest_of_contract (hx : StrictMono x) (hb : Nearest x b)
    {y : Fin n → ℝ}
    (h : ∀ i j, i < j → max (b i) (b j) ≤ y j - y i ∧ y j - y i ≤ x j - x i) :
    StrictMono y ∧ Nearest y b := by
  have hy : StrictMono y := by
    intro i j hij
    exact sub_pos.mp ((hb.pos i).trans_le ((le_max_left _ _).trans (h i j hij).1))
  have hall : ∀ i j, i ≠ j → b i ≤ |y i-y j| ∧ |y i-y j| ≤ |x i-x j| := by
    intro i j hne
    rcases hne.lt_or_gt with hij|hji
    · rw [abs_sub_comm (y i), abs_sub_comm (x i), abs_of_pos (sub_pos.mpr (hy hij)),
        abs_of_pos (sub_pos.mpr (hx hij))]
      exact ⟨(le_max_left _ _).trans (h i j hij).1, (h i j hij).2⟩
    · rw [abs_of_pos (sub_pos.mpr (hy hji)), abs_of_pos (sub_pos.mpr (hx hji))]
      exact ⟨(le_max_right _ _).trans (h j i hji).1, (h j i hji).2⟩
  refine ⟨hy, ⟨⟨hb.pos, fun i j hne => (hall i j hne).1⟩, ?_⟩⟩
  intro i
  obtain ⟨j,hij,he⟩ := hb.attains i
  exact ⟨j,hij,le_antisymm ((hall i j hij).2.trans_eq he) (hall i j hij).1⟩

/-- Shorten one gap to any prescribed admissible length. -/
theorem shorten_one (hid : PhaseIdentity) (hmax : PhaseMaximum)
    (hx : StrictMono x) (hb : Nearest x b) (hm : ∀ i, 0 ≤ m i)
    {i j : Fin n} (hadj : i.val + 1 = j.val)
    {d : ℝ} (hlow : max (b i) (b j) ≤ d) (hupp : d ≤ x j - x i) :
    ∃ y : Fin n → ℝ, StrictMono y ∧ Nearest y b ∧ energy x m 0 ≤ energy y m 0 ∧
      y j - y i = d ∧ (∀ a, a ≤ i → y a = x a) ∧
      ∀ a c, i < a → a < c → y c - y a = x c - x a := by
  have hij : i < j := by omega
  let h := x j - x i - d
  let R := fun a : Fin n => i < a
  let y := move R x h
  have hd : 0 < d := lt_of_lt_of_le (hb.pos i) ((le_max_left _ _).trans hlow)
  have hh : 0 ≤ h := sub_nonneg.mpr hupp
  have hl (a) (ha : a ≤ i) : y a = x a := if_neg (not_lt.mpr ha)
  have hr (a) (ha : i < a) : y a = x a - h := if_pos ha
  have left (a) (ha : a ≤ i) : b a ≤ x i - x a + d := by
    rcases ha.eq_or_lt with rfl|hlt
    · simpa using (show b a ≤ d from (le_max_left _ _).trans hlow)
    · have h₀ := (le_max_left _ _).trans (max_le_gap hx hb.toAdmissible hlt)
      exact h₀.trans (le_add_of_nonneg_right hd.le)
  have right (a) (ha : j ≤ a) : b a ≤ x a - x j + d := by
    rcases ha.eq_or_lt with he|hlt
    · rw [← he,sub_self,zero_add]
      exact (le_max_right _ _).trans hlow
    · have h₀ := (le_max_right _ _).trans (max_le_gap hx hb.toAdmissible hlt)
      exact h₀.trans (le_add_of_nonneg_right hd.le)
  have hdist (a c) (hac : a < c) :
      max (b a) (b c) ≤ y c - y a ∧ y c - y a ≤ x c - x a := by
    have hold := max_le_gap hx hb.toAdmissible hac
    by_cases hc : c ≤ i
    · rw [hl c hc,hl a (hac.le.trans hc)]
      exact ⟨hold, le_rfl⟩
    rw [hr c (lt_of_not_ge hc)]
    by_cases ha : a ≤ i
    · have hjc : j ≤ c := by omega
      rw [hl a ha]
      constructor
      · apply max_le
        · dsimp [h]
          linarith only [left a ha, hx.monotone hjc]
        · dsimp [h]
          linarith only [right c hjc, hx.monotone ha]
      · linarith only [hh]
    · rw [hr a (lt_of_not_ge ha), sub_sub_sub_cancel_right]
      exact ⟨hold,le_rfl⟩
  obtain ⟨hy,hyb⟩ := nearest_of_contract hx hb hdist
  refine ⟨y,hy,hyb,?_,?_,hl,?_⟩
  · let p := (x i + h + x j)/2
    have hlp : x i < p-h := by dsimp [p,h]; linarith only [hd]
    have hrp : p < x j := by dsimp [p,h]; linarith only [hd]
    apply energy_le_move R hid hmax (p := p) hh hm hx.injective hy.injective
    · intro a ha
      exact lt_of_le_of_lt (hx.monotone (not_lt.mp ha)) hlp
    · intro a ha
      change i < a at ha
      exact hrp.trans_le (hx.monotone (by omega))
  · rw [hr j hij,hl i le_rfl]
    change x j - (x j-x i-d) - x i = d
    ring
  · intro a c ha hc
    rw [hr a ha,hr c (ha.trans hc),sub_sub_sub_cancel_right]

/-- Prescribe all final gaps, from left to right. The gaps to the right
of the current one still have their original sizes. -/
theorem exists_shortened (hid : PhaseIdentity) (hmax : PhaseMaximum)
    (hx : StrictMono x) (hb : Nearest x b) (hm : ∀ i, 0 ≤ m i) :
    ∀ g : Fin n → Fin n → ℝ,
    (∀ i j : Fin n, i.val+1 = j.val → max (b i) (b j) ≤ g i j ∧ g i j ≤ x j-x i) →
    ∃ y : Fin n → ℝ, StrictMono y ∧ Nearest y b ∧ energy x m 0 ≤ energy y m 0 ∧
      ∀ i j : Fin n, i.val+1 = j.val → y j-y i = g i j := by
  intro g hg
  have step (k : ℕ) :
      ∃ y : Fin n → ℝ, StrictMono y ∧ Nearest y b ∧ energy x m 0 ≤ energy y m 0 ∧
        ∀ a c : Fin n, a.val + 1 = c.val → y c-y a = if c.val < k then g a c else x c-x a := by
    induction k with
    | zero => exact ⟨x,hx,hb,le_rfl,fun a c _ => by simp⟩
    | succ k ih =>
      obtain ⟨y,hy,hyb,hxy,hprev⟩ := ih
      by_cases hk : 0 < k ∧ k < n
      · let i : Fin n := ⟨k-1,by omega⟩
        let j : Fin n := ⟨k,hk.2⟩
        have adj : i.val+1 = j.val := by dsimp [i,j]; omega
        obtain ⟨hlo,hhi⟩ := hg i j adj
        have hj : j.val = k := rfl
        have now : g i j ≤ y j-y i := by rwa [hprev i j adj,if_neg (by omega)]
        obtain ⟨z,hz,hzb,hyz,he,hl,hr⟩ := shorten_one hid hmax hy hyb hm adj hlo now
        refine ⟨z,hz,hzb,hxy.trans hyz,?_⟩
        intro a c hac
        have hi : i.val = k-1 := rfl
        rcases lt_trichotomy c.val k with hc|hc|hc
        · rw [hl a (by omega),hl c (by omega),hprev a c hac, if_pos hc,if_pos (by omega)]
        · have ha : a = i := Fin.ext (by omega)
          have hc' : c = j := Fin.ext (by omega)
          rw [if_pos (by omega),ha,hc',he]
        · rw [hr a c (by omega) (by omega),hprev a c hac,if_neg (by omega),if_neg (by omega)]
      · refine ⟨y,hy,hyb,hxy,?_⟩
        intro a c hac
        rw [hprev a c hac]
        split_ifs <;> first | rfl | omega
  obtain ⟨y,hy,hyb,hxy,hclose⟩ := step n
  refine ⟨y,hy,hyb,hxy,?_⟩
  intro i j hij
  rw [hclose i j hij,if_pos j.isLt]

/-- In particular the gaps can be reduced to the larger adjacent spacing. -/
theorem exists_closed (hid : PhaseIdentity) (hmax : PhaseMaximum)
    (hx : StrictMono x) (hb : Nearest x b) (hm : ∀ i, 0 ≤ m i) :
    ∃ y : Fin n → ℝ, StrictMono y ∧ Nearest y b ∧ ClosedGaps n y b ∧
      energy x m 0 ≤ energy y m 0 := by
  obtain ⟨y,hy,hyb,hxy,hclose⟩ := exists_shortened hid hmax hx hb hm
    (fun i j => max (b i) (b j)) (fun i j _ => ⟨le_rfl,max_le_gap hx hb.toAdmissible (by omega)⟩)
  exact ⟨y,hy,hyb,hclose,hxy⟩

end WeightedHilbert.Compression
