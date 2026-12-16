import WeightedHilbert.TabFixed
import WeightedHilbert.TabSegments

/-!
# From scalar comparisons to the two ray tests

When the receiving ratio is one, move the sending argument as far as
the upper ratio permits, stopping at one half. In the other direction
the sending ratio is one and no motion of the argument is needed.
-/
noncomputable section
open Set
namespace WeightedHilbert.Tab
open Strings Stopping

variable {s t tb : Row} {X : Set ℝ} {P : ℝ → ℝ} {l h p q u C : ℝ}

private theorem w_mono (hu : u ∈ Ioo (0 : ℝ) 1) (hp : 0 < p) (hq : p ≤ q) :
    w p u ≤ w q u := by
  have hdp : 0 < 1-(1-p)*u := by nlinarith [mul_pos hp hu.1,hu.2]
  have hdq : 0 < 1-(1-q)*u := by nlinarith [mul_pos (hp.trans_le hq) hu.1,hu.2]
  unfold w
  rw [div_le_div_iff₀ hdp hdq]
  nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hq) hu.1.le) (sub_nonneg.mpr hu.2.le)]

theorem Front.slide (hf : Front P (t.target tb) h) (hP : Profile X P)
    (hb : tb.Valid X) (b : Bool) (hp : p ∈ Ioc (0 : ℝ) h) (hh : h ≤ 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hw : w p u ≤ 1/2) :
    ∃ z ∈ Icc (w p u) u, (1-u)*B t.ray tb.ray (1*u) 1 ≤ (1-z)*liftP b P z := by
  have hh₀ := hp.1.trans_le hp.2
  rw [one_mul,← hb.target_one _ hu.1]
  rcases le_or_gt u (1/(1+h)) with low|high
  · have hd : 0 < 1-(1-h)*u := by nlinarith [mul_pos hh₀ hu.1,hu.2]
    have hz : 1-w h u = (1-u)/(1-(1-h)*u) := by
      unfold w
      apply (eq_div_iff hd.ne').mpr
      rw [sub_mul,div_mul_cancel₀ _ hd.ne']
      ring
    have hle := w_le ⟨hh₀,hh⟩ hu
    refine ⟨w h u,⟨w_mono hu hp.1 hp.2,hle⟩,?_⟩
    rw [hz,div_mul_eq_mul_div]
    calc
      _ ≤ (1-u)*(P (w h u)/(1-(1-h)*u)) :=
        mul_le_mul_of_nonneg_left (hf.low u hu low) (sub_nonneg.mpr hu.2.le)
      _ ≤ _ := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (hP.le_lift b ⟨(w_pos hh₀ hu).le,hle.trans hu.2.le⟩) hd.le)
          (sub_nonneg.mpr hu.2.le)
  · have hhalf : (1:ℝ)/2 ≤ u := by
      apply le_trans _ high.le
      exact one_div_le_one_div_of_le (by positivity) (by linarith only [hh])
    refine ⟨1/2,⟨hw,hhalf⟩,?_⟩
    linarith only [hf.high u hu high,hP.le_lift b (z := 1/2) (by norm_num)]

theorem Back.slide (hf : Back X P (t.target tb) C l h) (hP : Profile X P)
    (hb : tb.Valid X) (b : Bool) (hl : 0 ≤ l) (hh : h ≤ 1)
    (hq : q ∈ Icc l h) (hq₀ : 0 < q)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hw : w 1 u ≤ 1/2) :
    ∃ z ∈ Icc (w 1 u) u, (1-u)*B t.ray tb.ray (q*u) q ≤ (1-z)*liftP b P z := by
  have he : w 1 u = u := by simp [w]
  rw [he] at hw ⊢
  refine ⟨u,⟨le_rfl,le_rfl⟩,?_⟩
  rw [← hb.target_eq t hq₀ hu.1]
  exact mul_le_mul_of_nonneg_left
    ((hf.interior hP.pieces (t.target_affine tb) hl hh hq hq₀ ⟨hu.1,hw⟩).trans
      (hP.le_lift b ⟨hu.1.le,hu.2.le⟩)) (sub_nonneg.mpr hu.2.le)

theorem Forward.tests (hf : Forward s (t.target tb) l h)
    (hs : s.Valid X) (ht : t.Valid X) (hb : tb.Valid X)
    (hl : ρ ≤ l) (hh : h ≤ 1) (hp : p ∈ Icc l h) :
    First s.ray t.ray tb.ray p 1 ∧ Slide s.ray t.ray tb.ray p 1 :=
  ⟨hf.first hs ht hb hl hh hp,fun _ hu hw =>
    hf.slide.slide hs.profile hb s.lifted ⟨rho_pos.trans_le (hl.trans hp.1),hp.2⟩ hh hu hw⟩

theorem Back.tests (hf : Back X s.P (t.target tb) (s.T-s.A) l h)
    (hs : s.Valid X) (hb : tb.Valid X)
    (hl : 0 ≤ l) (hh : h ≤ 1) (hq : q ∈ Icc l h) (hq₀ : 0 < q) :
    First s.ray t.ray tb.ray 1 q ∧ Slide s.ray t.ray tb.ray 1 q :=
  ⟨hf.first_test hs hb hq hq₀ hh,fun _ hu hw =>
    hf.slide hs.profile hb s.lifted hl hh hq hq₀ hu hw⟩

theorem Incoming.entry {E : Ends} {j : Label} (hf : Incoming X E j (t.target tb))
    (he : EndValid E X) (ht : t.Valid X) (hb : tb.Valid X) :
    Entry (liftEnds E) j t.ray tb.ray := by
  intro i p q hcut
  rcases hcut with ⟨rfl,rfl,rfl,hq⟩|⟨rfl,rfl,rfl,hp⟩|⟨rfl,rfl,rfl,hq⟩|⟨rfl,rfl,rfl,hp⟩
  · have h := hf.one rfl
    constructor
    · rw [one_mul,← hb.target_first t hq.1]
      exact h.first _ ⟨hq.1,hq.2.trans sigma_lt_one.le⟩ hq.1.le hq.2
    · exact fun _ hu hw => h.slide (he.profile 0) hb false le_rfl sigma_lt_one.le
        ⟨hq.1.le,hq.2⟩ hq.1 hu hw
  · obtain ⟨h,hf⟩ := hf.zero rfl
    constructor
    · rw [← hb.target_one t zero_lt_one]
      exact (mul_le_mul_of_nonneg_right hp.2 (ht.target_nonneg hb)).trans h
    · exact fun _ hu hw => hf.slide (he.profile 1) hb true hp sigma_lt_one.le hu hw
  · have h := hf.three rfl
    have hq₀ := sigma_pos.trans_le hq.1
    constructor
    · rw [one_mul,← hb.target_first t hq₀]
      exact h.first _ ⟨hq₀,hq.2.trans rho_lt_one.le⟩ hq.1 hq.2
    · exact fun _ hu hw => h.slide (he.profile 2) hb false sigma_pos.le rho_lt_one.le hq hq₀ hu hw
  · obtain ⟨h,hf⟩ := hf.two rfl
    constructor
    · rw [← hb.target_one t zero_lt_one]
      exact (mul_le_mul_of_nonneg_right hp.2 (ht.target_nonneg hb)).trans h
    · exact fun _ hu hw => hf.slide (he.profile 3) hb false
        ⟨sigma_pos.trans_le hp.1,hp.2⟩ rho_lt_one.le hu hw

end WeightedHilbert.Tab
