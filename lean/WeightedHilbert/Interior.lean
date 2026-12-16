import WeightedHilbert.StringsAssignments

/-!
# Which sites can use the larger allowance?

An internal regular string contains 33 to 55 consecutive sites. On its
inside, adjacent spacings have ratio greater than 15/16. Just beyond
each end there is a site whose spacing is less than 3/16 times the
spacing at that end. This condition refers solely to the original
nearest spacings, which are unchanged under closing the gaps.
-/
noncomputable section
namespace WeightedHilbert.Strings
open Set Stopping

variable {n m k : ℕ} {b : Fin n → ℝ} {p q : Fin m → ℝ} {a d : Label}
  {e : Fin m → Fin n}

def ToLeft (b : Fin n → ℝ) (j : Fin n) :=
  ∃ i, i.val + 1 = j.val ∧ b i < σ * b j

def ToRight (b : Fin n → ℝ) (j : Fin n) :=
  ∃ i, j.val + 1 = i.val ∧ b i < σ * b j

def CloseInside (b : Fin n → ℝ) (l r : Fin n) :=
  ∀ i j : Fin n, l ≤ i → i.val + 1 = j.val → j ≤ r →
    η * max (b i) (b j) < min (b i) (b j)

/-- The interval [l,r] contains s and has exactly m points. -/
def InteriorLength (b : Fin n → ℝ) (s : Fin n) (m : ℕ) : Prop :=
  ∃ l r : Fin n, 33 ≤ m ∧ m ≤ 55 ∧ l ≤ s ∧ s ≤ r ∧ l.val+m = r.val+1 ∧
    ToLeft b l ∧ ToRight b r ∧ CloseInside b l r

def Interior (b : Fin n → ℝ) (s : Fin n) := ∃ m, InteriorLength b s m

/-- Membership in a regular block of either active length. -/
def ActiveBlock (b : Fin n → ℝ) (s : Fin n) :=
  ∃ m, (m = 42 ∨ m = 43) ∧ InteriorLength b s m

/-- The information inherited by a subinterval of the original indices. -/
structure Placement (b : Fin n → ℝ) (e : Fin m → Fin n)
    (a d : Label) (p q : Fin m → ℝ) : Prop where
  step : ∀ i j : Fin m, i.val+1 = j.val →
    (e i).val+1 = (e j).val ∧
    p i = b (e i) / max (b (e i)) (b (e j)) ∧
    q j = b (e j) / max (b (e i)) (b (e j))
  lower : a = 0 → ∀ i : Fin m, i.val = 0 → ToLeft b (e i)
  upper : d = 0 → ∀ j : Fin m, j.val+1 = m → ToRight b (e j)

lemma Placement.offset (hr : Placement b e a d p q) (z : Fin m) (hz : z.val = 0)
    (i : Fin m) : (e i).val = (e z).val + i.val := by
  cases m with
  | zero => exact z.elim0
  | succ k =>
    induction i using Fin.induction with
    | zero => rw [show (0 : Fin (k+1)) = z by exact Fin.ext hz.symm,hz,add_zero]
    | succ i ih =>
      rw [← (hr.step i.castSucc i.succ rfl).1,ih]
      rfl

lemma Placement.interior (hb : ∀ i, 0 < b i) (hr : Placement b e a d p q)
    (hc : Candidate m a d) (h : ∀ i j : Fin m, i.val+1 = j.val → η < min (p i) (q j))
    (s : Fin m) : InteriorLength b (e s) m := by
  obtain ⟨ha,hd,hl,hu⟩ := hc
  let z : Fin m := ⟨0,by omega⟩
  let t : Fin m := ⟨m-1,by omega⟩
  have ht : t.val+1 = m := by dsimp [t]; omega
  have off := hr.offset z rfl
  have hs := off s
  have he := off t
  refine ⟨e z,e t,hl,hu,by omega,by omega,by omega,hr.lower ha z rfl,hr.upper hd t ht,?_⟩
  intro x y hx hxy hy
  let i : Fin m := ⟨x.val-(e z).val,by omega⟩
  let j : Fin m := ⟨y.val-(e z).val,by omega⟩
  have hij : i.val+1 = j.val := by dsimp [i,j]; omega
  have hex : e i = x := Fin.ext (by rw [off]; dsimp [i]; omega)
  have hey : e j = y := Fin.ext (by rw [off]; dsimp [j]; omega)
  obtain ⟨_,hi,hj⟩ := hr.step i j hij
  have hp := h i j hij
  rw [hi,hj,hex,hey,lt_min_iff] at hp
  have hm : 0 < max (b x) (b y) := lt_max_of_lt_left (hb _)
  exact lt_min ((lt_div_iff₀ hm).mp hp.1) ((lt_div_iff₀ hm).mp hp.2)

lemma cut_labels {p q : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) (hq : q ∈ Ioc (0 : ℝ) 1)
    (hone : p = 1 ∨ q = 1) (hcut : min p q < ρ) :
    ∃ i j, Across i j p q ∧ (i = 0 → q < σ) ∧ (j = 0 → p < σ) := by
  rcases hone with rfl|rfl
  · rw [min_eq_right hq.2] at hcut
    rcases lt_or_ge q σ with h|h
    · exact ⟨0,1, Or.inl ⟨rfl,rfl,rfl,hq.1,h.le⟩, fun _ => h, by simp⟩
    · exact ⟨2,3, Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,h,hcut.le⟩)),by simp,by simp⟩
  · rw [min_eq_left hp.2] at hcut
    rcases lt_or_ge p σ with h|h
    · exact ⟨1,0, Or.inr (Or.inl ⟨rfl,rfl,rfl,hp.1,h.le⟩), by simp, fun _ => h⟩
    · exact ⟨3,2, Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,h,hcut.le⟩)),by simp,by simp⟩

private lemma smaller {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a/max a b < σ) : a < σ*b := by
  have he : a ≤ b := by
    by_contra! hr
    rw [max_eq_left hr.le,div_self ha.ne'] at h
    exact sigma_lt_one.not_gt h
  rw [max_eq_right he] at h
  exact (div_lt_iff₀ hb).mp h

lemma Placement.toLeft (hb : ∀ i, 0 < b i) (hr : Placement b e a d p q)
    {i j : Fin m} (hij : i.val+1 = j.val) (hi : p i < σ) :
    ToLeft b (e j) := by
  obtain ⟨he,hp,_⟩ := hr.step i j hij
  rw [hp] at hi
  exact ⟨e i,he,smaller (hb _) (hb _) hi⟩

lemma Placement.toRight (hb : ∀ i, 0 < b i) (hr : Placement b e a d p q)
    {i j : Fin m} (hij : i.val+1 = j.val) (hj : q j < σ) :
    ToRight b (e i) := by
  obtain ⟨he,_,hq⟩ := hr.step i j hij
  rw [hq,max_comm] at hj
  exact ⟨e j,he,smaller (hb _) (hb _) hj⟩

lemma full_placement {x : Fin n → ℝ} (hc : ClosedGaps n x b) :
    Placement b id 2 2 (forward x b) (backward x b) := by
  refine ⟨?_, by simp, by simp⟩
  intro i j hij
  exact ⟨hij,(forward_eq hij).trans (by rw [hc _ _ hij]; rfl),
    (backward_eq hij).trans (by rw [hc _ _ hij]; rfl)⟩

end WeightedHilbert.Strings
