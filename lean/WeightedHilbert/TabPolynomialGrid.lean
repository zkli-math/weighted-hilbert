import WeightedHilbert.TabPolynomialCell

/-!
# Coverage at endpoints of the grid

Choose the interval ending at a given grid point whenever possible.
This gives the correct value at 1/999. Only the lower endpoint of
a first-neighbor test needs the interval starting at the given point,
and in that case the point is different from 1/999.
-/
noncomputable section
open Set
namespace WeightedHilbert.Tab.D4

variable {d : D4Input} {R : ℕ → Row} {rev : ℕ → ℕ} {Y : List ℚ} {J : ℚ → D4Values}
  {a b : ℚ} {ys : List ℚ} {c : Cell} {y : ℝ}

def cell (J : ℚ → D4Values) (a b : ℚ) : Cell := ⟨a,b,J a,J b⟩

/-- A predicate holding at the initial point and failing at the final
point changes from true to false on some consecutive pair. -/
lemma transition (p : ℚ → Prop) (ha : p a) (h1 : ¬p 1)
    (h : traverse d J a (J a) ys = true) :
    ∃ r s : ℚ, (r,s) ∈ (a::ys).zip ys ∧ batch d (cell J r s) = true ∧ p r ∧ ¬p s := by
  classical
  induction ys generalizing a with
  | nil =>
    rw [traverse,decide_eq_true_eq] at h
    exact (h1 (h ▸ ha)).elim
  | cons b ys ih =>
    simp only [traverse,Bool.and_eq_true] at h
    rw [List.zip_cons_cons]
    by_cases hb : p b
    · obtain ⟨r,s,hm,hc,hr,hs⟩ := ih hb h.2
      exact ⟨r,s,List.mem_cons_of_mem _ hm,hc,hr,hs⟩
    · exact ⟨a,b,List.mem_cons_self,h.1,ha,hb⟩

lemma locate (hc : d4Check d Y J = true) (p : ℚ → Prop) (h0 : p 0) (h1 : ¬p 1) :
    ∃ a b : ℚ, (a,b) ∈ Y.zip Y.tail ∧ batch d (cell J a b) = true ∧ p a ∧ ¬p b := by
  cases Y with
  | nil => simp [d4Check] at hc
  | cons a ys =>
    simp only [d4Check,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact transition p (hc.1.symm ▸ h0) h1 hc.2

structure Verified (d : D4Input) (R : ℕ → Row) (rev : ℕ → ℕ) (c : Cell) (y : ℝ) : Prop
    extends AdmissiblePoint c y where
  work : batch d c = true
  receive : ∀ j < d.rows.size, Receiver d c j (R j) (R (rev j)) y

lemma verify (h : D4Bridge d R rev Y J) (hm : (a,b) ∈ Y.zip Y.tail)
    (hb : batch d (cell J a b) = true) (hy : y ∈ Icc (a:ℝ) b) (hp : 0 < y)
    (hr : a = 1/999 → (a:ℝ) < y) : Verified d R rev (cell J a b) y := by
  have hok : (cell J a b).ok = true := by
    simp only [batch,Bool.and_eq_true] at hb
    exact hb.1.1.1.1.1.1.1.1
  have ha : AdmissiblePoint (cell J a b) y := ⟨hok,hy,hp,hr⟩
  refine ⟨ha,hb,?_⟩
  intro j hj
  obtain ⟨ht,hl,hlift⟩ := h.rows j hj
  obtain ⟨h1,h2⟩ := h.pass a b hm ha.bounds.1 ha.bounds.2.1 ha.bounds.2.2.1 j hj y hy ha.unit
  exact ⟨ht,hl,hlift,h1,h2⟩

structure Cover (d : D4Input) (R : ℕ → Row) (rev : ℕ → ℕ) : Prop where
  knots : ∀ x ∈ d.X, x ∈ Icc (0:ℚ) (1/2)
  inside : ∀ i j : ℕ, i < d.rows.size → Sender d (internal d (i,j)) (R i).P
  outside : ∀ z < 4, ∀ p q : ℤ, ∀ j : ℕ,
    Sender d (enter d z p q j) (line d.X d.Z[z]!.toList)
  left : ∀ y ∈ Ioc (0:ℝ) 1, ∃ c : Cell, Verified d R rev c y ∧ (c.a:ℝ) < y
  right : ∀ y ∈ Ioo (0:ℝ) 1, y ≠ 1/999 → ∃ c : Cell, Verified d R rev c y ∧ y < c.b

/-- Obtain both forms of interval coverage without any continuity
assumption on the rows at the modification threshold. -/
theorem cover (h : D4Bridge d R rev Y J) (hc : d4Check d Y J = true) : Cover d R rev := by
  refine ⟨h.knots,fun i _ hi => ⟨(h.rows i hi).1,(h.rows i hi).2.1⟩,
    fun z hz _ _ _ => ⟨h.ends z hz,rfl⟩,?_,?_⟩
  · intro y hy
    obtain ⟨a,b,hm,hb,h₁,h₂⟩ := locate hc (fun r => (r:ℝ) < y)
      (by simpa using hy.1) (by simpa using not_lt.mpr hy.2)
    exact ⟨_,verify h hm hb ⟨h₁.le,le_of_not_gt h₂⟩ hy.1 (fun _ => h₁),h₁⟩
  · intro y hy hn
    obtain ⟨a,b,hm,hb,h₁,h₂⟩ := locate hc (fun r => (r:ℝ) ≤ y)
      (by simpa using hy.1.le) (by simpa using not_le.mpr hy.2)
    have hlt := lt_of_not_ge h₂
    refine ⟨_,verify h hm hb ⟨h₁,hlt.le⟩ hy.1 ?_,hlt⟩
    intro ha
    exact lt_of_le_of_ne h₁ (fun he => hn (by rw [← he,ha]; norm_num))

end WeightedHilbert.Tab.D4
