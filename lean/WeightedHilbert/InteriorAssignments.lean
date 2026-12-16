import WeightedHilbert.InteriorCosts
import WeightedHilbert.Verification

/-!
# Keeping the smaller allowance on the tabulated strings

The induction is the one for joining two adjacent strings. Here we
remember where each sublist lies in the original configuration, so that
the stronger estimate can be stated on the original indices. Only a
configuration with an interior string can require the regular check.
-/
noncomputable section
namespace WeightedHilbert.Strings
open Stopping Set

variable {n m k : ℕ} {b : Fin n → ℝ} {p q : Fin m → ℝ} {a d : Label}
  {e : Fin m → Fin n} {E : Ends} {c τ w : ℝ} {r l : Fin m → Ray}

/-- The level on both sites of a tabulated pair is at most τ. -/
def Modest (r l : Ray) : Prop := r.T + l.T ≤ 2*Real.pi*tabLevel

/-- Retain the origin of each pair of consecutive rays. The position in
the model matters when comparing the masses of two neighboring sites. -/
def ModelGap (E : Ends) (b : Fin n → ℝ) (w : ℝ) (x : Fin n)
    (r l r' l' : Ray) : Prop :=
  ∃ (h : ℕ) (i j : Fin h) (v : Fin h → ℂ), i.val+1 = j.val ∧
    Regular.ModelRows E w v ∧
    (∃ (u t : Fin h → ℝ) (f : Fin h → Fin n), Placement b f 0 0 u t ∧
      Candidate h 0 0 ∧ (∀ i j : Fin h, i.val+1 = j.val → η < min (u i) (t j)) ∧ f i = x) ∧
    let F := Regular.ray (mass v) (2 * Real.pi * w)
    r = F i ∧ l = F i.rev ∧ r' = F j ∧ l' = F j.rev

def Pairs (E : Ends) (b : Fin n → ℝ) (w : ℝ) (e : Fin m → Fin n)
    (p q : Fin m → ℝ) (r l : Fin m → Ray) : Prop :=
  ∀ i j : Fin m, i.val + 1 = j.val → η < min (p i) (q j) →
    (Modest (r i) (l i) ∧ Modest (r j) (l j)) ∨
    ModelGap E b w (e i) (r i) (l i) (r j) (l j)

def LocalBound (E : Ends) (b : Fin n → ℝ) (w : ℝ) (m : ℕ) : Prop :=
  ∀ a d (p q : Fin m → ℝ) (e : Fin m → Fin n), Ratios a d p q → Placement b e a d p q →
    ∃ r l, Linked E (envelope w) a d p q r l ∧
      (∀ i, (r i).T + (l i).T ≤ 2*Real.pi*siteLevel b w (e i)) ∧ Pairs E b w e p q r l

lemma Linked.weaken (h : Linked E τ a d p q r l) (hc : τ ≤ c) :
    Linked E c a d p q r l := by
  exact ⟨h.goodR,h.goodL,h.slopeR,h.slopeL,
    fun i => (h.budget i).trans (mul_le_mul_of_nonneg_left hc (by positivity)),
    h.left,h.right,h.next⟩

lemma local_uncut (hc : TestPoint w) (hb : ∀ i, 0 < b i)
    (reg : (∃ i, Interior b i) → Regular.AllModels E w) (tab : TableCertificate E tabLevel)
    (hn : 1 ≤ m) (hr : Ratios a d p q) (pl : Placement b e a d p q) (hs : Above ρ p q) :
    ∃ r l, Linked E (envelope w) a d p q r l ∧
      (∀ i, (r i).T + (l i).T ≤ 2*Real.pi*siteLevel b w (e i)) ∧ Pairs E b w e p q r l := by
  have key (g : ℕ) (good : ValidMark m a d g)
      (small : ∀ i j : Fin m, i.val+1 = j.val → g = j.val → min (p i) (q j) ≤ η) :
      ∃ r l, Linked E (envelope w) a d p q r l ∧
        (∀ i, (r i).T + (l i).T ≤ 2*Real.pi*siteLevel b w (e i)) ∧ Pairs E b w e p q r l := by
    obtain ⟨r,l,rows⟩ := tab.extend hn hr.singleton good
    exact ⟨r,l,(rows.linked hr hs small).weaken hc.le_envelope,
      fun i => (rows.budget i).trans (mul_le_mul_of_nonneg_left (min_site hc b (e i)) (by positivity)),
      fun i j _ _ => Or.inl ⟨rows.budget i,rows.budget j⟩⟩
  by_cases cand : Candidate m a d
  · by_cases mark : ∃ i j : Fin m, i.val+1 = j.val ∧ min (p i) (q j) ≤ η
    · obtain ⟨i,j,hij,hbad⟩ := mark
      refine key j.val (Or.inl ⟨cand,by omega,j.isLt⟩) ?_
      intro i' j' hij' hg
      have ei : i' = i := Fin.ext (by omega)
      have ej : j' = j := Fin.ext hg.symm
      rwa [ei,ej]
    have high : ∀ i j : Fin m, i.val+1 = j.val → η < min (p i) (q j) :=
      fun i j hij => lt_of_not_ge (fun h => mark ⟨i,j,hij,h⟩)
    have inside := pl.interior hb cand high
    obtain ⟨rfl,rfl,hlo,hhi⟩ := cand
    obtain ⟨v,wit⟩ := reg ⟨_,m,inside ⟨0,hn⟩⟩ m hlo hhi
    have linked := wit.rows.linked hr (fun i j hij => (high i j hij).le)
    refine ⟨_,_,linked.weaken (hc.level_le m),?_,?_⟩
    · intro i
      rw [(inside i).level hb]
      exact linked.budget i
    · intro i j hij _
      exact Or.inr ⟨m,i,j,v,hij,wit,⟨p,q,e,pl,⟨rfl,rfl,hlo,hhi⟩,high,rfl⟩,rfl,rfl,rfl,rfl⟩
  · exact key 0 (Or.inr ⟨cand,rfl⟩) (fun i j hij hg => by omega)

lemma local_join {n k m h : ℕ} {b : Fin n → ℝ} (hb : ∀ i, 0 < b i)
    {p q : Fin h → ℝ} {e : Fin h → Fin n} {s t : Label}
    (hlen : k+m = h) (hk : 0 < k) (hm : 0 < m)
    (hs₁ : LocalBound E b w k) (hs₂ : LocalBound E b w m)
    (hr : Ratios a d p q) (pl : Placement b e a d p q) (cut : JoinAt k s t p q)
    (strict : ∀ i j : Fin h, i.val+1 = k → j.val = k →
      (s = 0 → q j < σ) ∧ (t = 0 → p i < σ)) :
    ∃ r l, Linked E (envelope w) a d p q r l ∧
      (∀ i, (r i).T + (l i).T ≤ 2*Real.pi*siteLevel b w (e i)) ∧ Pairs E b w e p q r l := by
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
  have hp₁ : Placement b (e ∘ Fin.castAdd m) a s (p ∘ Fin.castAdd m) (q ∘ Fin.castAdd m) := by
    refine ⟨fun x y hxy => pl.step _ _ hxy,fun ha x hx => pl.lower ha _ hx,?_⟩
    intro hs x hx
    exact pl.toRight hb (i := Fin.castAdd m x) (j := j) hx ((strict (Fin.castAdd m x) j hx hj).1 hs)
  have hp₂ : Placement b (e ∘ Fin.natAdd k) t d (p ∘ Fin.natAdd k) (q ∘ Fin.natAdd k) := by
    constructor
    · intro x y hxy
      exact pl.step (Fin.natAdd k x) (Fin.natAdd k y) (by
        rw [Fin.coe_natAdd,Fin.coe_natAdd]; omega)
    · intro ht x hx
      have hx' : (Fin.natAdd k x).val = k := by rw [Fin.coe_natAdd,hx,add_zero]
      exact pl.toLeft hb (i := i) (j := Fin.natAdd k x) (hi.trans hx'.symm)
        ((strict _ _ hi hx').2 ht)
    · intro hd x hx
      exact pl.upper hd (Fin.natAdd k x) (by rw [Fin.coe_natAdd]; omega)
  obtain ⟨r₁,l₁,h₁,hb₁,he₁⟩ := hs₁ _ _ _ _ _ hr₁ hp₁
  obtain ⟨r₂,l₂,h₂,hb₂,he₂⟩ := hs₂ _ _ _ _ _ hr₂ hp₂
  refine ⟨_,_,h₁.append hk hm h₂ cut,?_,?_⟩
  · intro x
    induction x using Fin.addCases with
    | left x => rw [Fin.append_left,Fin.append_left]; exact hb₁ x
    | right x => rw [Fin.append_right,Fin.append_right]; exact hb₂ x
  intro x y
  induction x using Fin.addCases with
  | left x =>
    induction y using Fin.addCases with
    | left y =>
      simp only [Fin.append_left]
      exact he₁ x y
    | right y =>
      intro hxy hmin
      rw [Fin.coe_castAdd,Fin.coe_natAdd] at hxy
      have hc := cut (Fin.castAdd m x) (Fin.natAdd k y) (by rw [Fin.coe_castAdd]; omega)
        (by rw [Fin.coe_natAdd]; omega)
      obtain ⟨a₁,a₂⟩ := lt_min_iff.mp hmin
      exfalso
      rcases hc with ⟨_,_,_,_,h⟩|⟨_,_,_,_,h⟩|⟨_,_,_,_,h⟩|⟨_,_,_,_,h⟩ <;>
        simp only [η,σ,ρ] at a₁ a₂ h <;> linarith only [a₁,a₂,h]
  | right x =>
    induction y using Fin.addCases with
    | left y =>
      rw [Fin.coe_natAdd,Fin.coe_castAdd]; intro hxy; omega
    | right y =>
      simp only [Fin.coe_natAdd,Fin.append_right]
      intro hxy
      exact he₂ x y (by omega)

theorem local_bound (hc : TestPoint w) (hb : ∀ i, 0 < b i)
    (reg : (∃ i, Interior b i) → Regular.AllModels E w) (tab : TableCertificate E tabLevel)
    (m : ℕ) (hm : 1 ≤ m) : LocalBound E b w m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a d p q e hr pl
    by_cases h : ∃ i j : Fin m, i.val + 1 = j.val ∧ min (p i) (q j) < ρ
    · obtain ⟨i,j,hij,hcut⟩ := h
      obtain ⟨s,t,hst,hs,ht⟩ := cut_labels (hr.right i) (hr.left j) (hr.edge i j hij) hcut
      refine local_join hb (k := j.val) (m := m-j.val) (s := s) (t := t)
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
    · exact local_uncut hc hb reg tab hm hr pl
        (fun i j hij => le_of_not_gt (fun hcut => h ⟨i,j,hij,hcut⟩))

end WeightedHilbert.Strings
