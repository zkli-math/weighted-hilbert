import WeightedHilbert.TabPolynomialGrid

/-!
# Full domains of the forward and backward tests

Only the first comparison has a positive, included lower endpoint.
In the backward slide the varying endpoints use the closed right end,
and every strictly interior knot is covered on its open range.
-/
noncomputable section
open Set
namespace WeightedHilbert.Tab.D4
open Strings

variable {d : D4Input} {R : ℕ → Row} {rev : ℕ → ℕ}
  {P : ℝ → ℝ} {y : ℝ} {l g h : ℚ} {mix : Bool} {α : Type} {jobs : Array α} {f : α → Job}

lemma allowed_self {m : PolyMode} (hy : 0 ≤ y) (he : Poly.arg m y = y) : Allowed m y := by
  rw [Allowed,he]
  exact ⟨le_rfl,mul_le_of_le_one_left hy rho_lt_one.le⟩

lemma allowed_plain (hy : y ∈ Ioc (0:ℝ) 1) (hm : mix = true → ρ ≤ y) :
    Allowed (.plain mix) y := by
  cases mix
  · exact allowed_self hy.1.le rfl
  · exact ⟨hy.2,by simpa [Poly.arg] using hm rfl⟩

lemma allowed_edge (hy : 0 < y) (hg : 0 < (g:ℝ)) (h1 : (g:ℝ) ≤ 1)
    (hm : mix = true → ρ ≤ (g:ℝ)) : Allowed (.edge g mix) y := by
  cases mix
  · exact allowed_self hy.le rfl
  · change y ≤ y/g ∧ ρ * (y/g) ≤ y
    have h0 : 0 ≤ y/(g:ℝ) := by positivity
    constructor
    · exact (le_div_iff₀ hg).mpr (mul_le_of_le_one_right hy.le h1)
    · exact (mul_le_mul_of_nonneg_right (hm rfl) h0).trans_eq (mul_div_cancel₀ _ hg.ne')

lemma allowed_knot {x : ℚ} (hx : (0:ℝ) ≤ x) (hy : 0 < y)
    (hr : y ∈ Ioo ((l:ℝ)*x) ((h:ℝ)*x)) (h1 : (h:ℝ) ≤ 1)
    (hm : mix = true → ρ ≤ (l:ℝ)) : Allowed (.knot x mix) y := by
  cases mix
  · exact allowed_self hy.le rfl
  · exact ⟨hr.2.le.trans (mul_le_of_le_one_left hx h1),
      (mul_le_mul_of_nonneg_right (hm rfl) hx).trans hr.1.le⟩

lemma Cover.front (w : Cover d R rev) {group : Array (ℕ × ℕ)} {i j : ℕ}
    (hw : ∀ c, batch d c = true → D4.front d c group g = true)
    (hg : 0 < g) (he : (i,j) ∈ group) (hi : i < d.rows.size) (hj : j < d.rows.size) :
    FrontPoints (R i).P ((R j).target (R (rev j))) g := by
  constructor
  · intro y hy hcut
    obtain ⟨c,hc,ha⟩ := w.left y ⟨hy.1,hy.2.le⟩
    have htest := hw c hc.work
    have ht : c.a < 1/(1+g) := (Rat.cast_lt (K := ℝ)).mp (by simpa using ha.trans_le hcut)
    rw [D4.front,Bool.and_eq_true,if_pos ht] at htest
    exact test_point htest.1 he hc.toAdmissiblePoint (w.inside i j hi)
      (hc.receive j hj) hg (allowed_self hy.1.le rfl)
  · intro y hy hcut
    obtain ⟨c,hc,_⟩ := w.left y ⟨hy.1,hy.2.le⟩
    have htest := hw c hc.work
    have ht : 1/(1+g) < c.b := (Rat.cast_lt (K := ℝ)).mp (by simpa using hcut.trans_le hc.mem.2)
    rw [D4.front,Bool.and_eq_true,if_pos ht] at htest
    exact test_point htest.2 he hc.toAdmissiblePoint (w.inside i j hi)
      (hc.receive j hj) trivial (allowed_self hy.1.le rfl)

lemma Cover.band (w : Cover d R rev) (hl : (1:ℝ)/999 < l)
    (hlt : (l:ℝ) < h) (h1 : (h:ℝ) ≤ 1) (hy : y ∈ Icc (l:ℝ) h) :
    ∃ c : Cell, Verified d R rev c y ∧ l < c.b ∧ c.a < h := by
  have hy0 : 0 < y := (by norm_num : (0:ℝ)<1/999).trans (hl.trans_le hy.1)
  rcases hy.1.eq_or_lt with he|hlo
  · have hx : y < h := he ▸ hlt
    obtain ⟨c,hc,hb⟩ := w.right y ⟨hy0,hx.trans_le h1⟩ (hl.trans_le hy.1).ne'
    exact ⟨c,hc,Rat.cast_lt.mp (hy.1.trans_lt hb),Rat.cast_lt.mp (hc.mem.1.trans_lt hx)⟩
  · obtain ⟨c,hc,ha⟩ := w.left y ⟨hy0,hy.2.trans h1⟩
    exact ⟨c,hc,Rat.cast_lt.mp (hlo.trans_le hc.mem.2),Rat.cast_lt.mp (ha.trans_le hy.2)⟩

lemma Cover.back (w : Cover d R rev) {i : α}
    (hw : ∀ c, batch d c = true → D4.back d c jobs f l h mix = true)
    (hl : (1:ℝ)/999 < l) (hlt : (l:ℝ) < h) (h1 : (h:ℝ) ≤ 1)
    (hm : mix = true → ρ ≤ (l:ℝ)) (he : i ∈ jobs)
    (hs : Sender d (f i) P) (hj : (f i).index < d.rows.size) (hz : (f i).e = 0) :
    BackPoints d.X P ((R (f i).index).target (R (rev (f i).index)))
      (((f i).d:ℝ)/10^13) l h mix := by
  have hl0 : (0:ℝ) < l := (by norm_num : (0:ℝ)<1/999).trans hl
  constructor
  · intro y hy
    obtain ⟨c,hc,hg⟩ := w.band hl hlt h1 hy
    have ht := hw c hc.work
    rw [D4.back,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,if_pos hg] at ht
    have hp := test_point ht.1.1.1 he hc.toAdmissiblePoint hs (hc.receive _ hj)
      trivial (allowed_plain hc.unit (fun h => (hm h).trans hy.1))
    simpa only [pay,first,if_true,hz,Int.cast_zero,zero_div] using hp
  · intro g hg y hy
    have hu : (l:ℝ) ≤ g ∧ (g:ℝ) ≤ h := by
      rcases hg with rfl|rfl
      · exact ⟨le_rfl,hlt.le⟩
      · exact ⟨hlt.le,le_rfl⟩
    have hg1 := hu.2.trans h1
    obtain ⟨c,hc,ha⟩ := w.left y ⟨hy.1,by linarith [hy.2]⟩
    have ht := hw c hc.work
    rw [D4.back,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ht
    have htest : test d c jobs f (.edge g mix) = true := by
      have hcond : c.a < g/2 := (Rat.cast_lt (K := ℝ)).mp (by simpa using ha.trans_le hy.2)
      rcases hg with rfl|rfl
      · simpa only [if_pos hcond] using ht.1.1.2
      · simpa only [if_pos hcond] using ht.1.2
    have hg0 := hl0.trans_le hu.1
    exact test_point htest he hc.toAdmissiblePoint hs (hc.receive _ hj)
      (Rat.cast_pos.mp hg0) (allowed_edge hy.1 hg0 hg1 (fun h => (hm h).trans hu.1))
  · intro x hx y hy
    have hx0 : (0:ℝ) ≤ x := Rat.cast_nonneg.mpr (w.knots _ hx).1
    have hx1 : (x:ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K:=ℝ)).mpr (w.knots _ hx).2
    have hy0 := (mul_nonneg hl0.le hx0).trans_lt hy.1
    have hy1 := hy.2.trans_le (mul_le_of_le_one_left hx0 h1)
    obtain ⟨c,hc,ha⟩ := w.left y ⟨hy0,by linarith⟩
    have ht := hw c hc.work
    rw [D4.back,Bool.and_eq_true] at ht
    have htest := List.all_eq_true.mp ht.2 x hx
    have hcond : l*x < c.b ∧ c.a < h*x :=
      ⟨(Rat.cast_lt (K:=ℝ)).mp (by simpa using hy.1.trans_le hc.mem.2),
        (Rat.cast_lt (K:=ℝ)).mp (by simpa using ha.trans hy.2)⟩
    rw [if_pos hcond] at htest
    exact test_point htest he hc.toAdmissiblePoint hs (hc.receive _ hj)
      trivial (allowed_knot hx0 hy0 hy h1 hm)

end WeightedHilbert.Tab.D4
