import WeightedHilbert.TabIntegralProfile

/-! The passing integrals lie below the chords of the rounded endpoint estimates. -/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Tab.IntCheck

variable {n d a b l r : ℕ} {es hs ks : List ℕ} {x u v α β : ℝ}

lemma cut_iff (hd : 0 < d) :
    2*point n d*edge r ≤ 1 ↔ 2*n*r ≤ d*V := by
  have hv := V_pos
  unfold edge point
  field_simp
  norm_cast

lemma cut_iff' (hd : 0 < d) :
    1 ≤ 2*point n d*edge r ↔ d*V ≤ 2*n*r := by
  have hv := V_pos
  unfold edge point
  field_simp
  norm_cast

lemma noCut_imp (hd : 0 < d) (hb : 0 < b) (h : noCut n d a b l r = true) :
    Warmup.NoCrossing (edge l) (edge r) (point n d) (point a b) := by
  rw [Warmup.NoCrossing, cut_iff hb, cut_iff' hd, cut_iff hb, cut_iff' hd]
  simpa [noCut, or_assoc] using h

lemma sumP_chord (hl : 0 < l) (hm : meshOK l es = true) (hh : heightsOK es hs = true)
    (hu : 0 ≤ u) (hx : x ∈ Icc u v)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α+β = 1) (he : x = α*u + β*v) :
    sumP l es hs x ≤ α*sumP l es hs u + β*sumP l es hs v := by
  induction es generalizing hs l with
  | nil => simp [sumP,stepSum]
  | cons r es ih =>
    cases hs with
    | nil => simp [heightsOK] at hh
    | cons h hs =>
      obtain ⟨hlr,hm'⟩ := mesh_cons.mp hm
      obtain ⟨hh₀,hh'⟩ := heights_cons.mp hh
      have hv := hu.trans (hx.1.trans hx.2)
      have hx₀ := hu.trans hx.1
      have h₁ := edge_pos hl
      have h₂ := edge_pos (hl.trans hlr)
      have h₃ := Warmup.whole_chord h₁ (edge_lt hlr).le (a := u) (b := v) (x := x)
        (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) hα hβ hsum he
      have h₄ := ih (hl.trans hlr) hm' hh'
      unfold sumP at *
      simp only [stepSum]
      linarith only [mul_le_mul_of_nonneg_left h₃ (height_pos hh₀).le,h₄]

lemma sumM_chord (hl : 0 < l) (hm : meshOK l es = true) (hh : heightsOK es hs = true)
    (hd : 0 < d) (hb : 0 < b) (hs' : spanOK n d a b l es = true)
    (hx : x ∈ Icc (point n d) (point a b))
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α+β = 1) (he : x = α*point n d + β*point a b) :
    sumM l es hs x ≤ α*sumM l es hs (point n d) + β*sumM l es hs (point a b) := by
  induction es generalizing hs l with
  | nil => simp [sumM,stepSum]
  | cons r es ih =>
    cases hs with
    | nil => simp [heightsOK] at hh
    | cons h hs =>
      obtain ⟨hlr,hm'⟩ := mesh_cons.mp hm
      obtain ⟨hh₀,hh'⟩ := heights_cons.mp hh
      obtain ⟨hn,hs''⟩ := Bool.and_eq_true_iff.mp hs'
      have h₃ := Warmup.backward_chord (edge_pos hl) (edge_lt hlr).le
        (point_nonneg n d) hx (noCut_imp hd hb hn) hα hβ hsum he
      have h₄ := ih (hl.trans hlr) hm' hh' hs''
      unfold sumM at *
      simp only [stepSum]
      linarith only [mul_le_mul_of_nonneg_left h₃ (height_pos hh₀).le,h₄]

lemma valid.chord_le (h : valid es hs) (k : valid es ks) (hd : 0 < d) (hb : 0 < b)
    (hs' : spanOK n d a b start es = true) (hlt : point n d < point a b)
    (hu : totalJ es hs ks (point n d) ≤ u) (hv : totalJ es hs ks (point a b) ≤ v)
    (hx : x ∈ Icc (point n d) (point a b)) (hy : x ∈ Ioc (0:ℝ) 1) :
    passing (profile es hs) (profile es ks) x ≤ chord (point n d) (point a b) u v x := by
  have hp := sub_pos.mpr hlt
  let t := (point a b - x)/(point a b - point n d)
  let s := (x - point n d)/(point a b - point n d)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.2) hp.le
  have hs₀ : 0 ≤ s := div_nonneg (sub_nonneg.mpr hx.1) hp.le
  have he : t+s = 1 := by unfold t s; field_simp; ring
  have hw : x = t*point n d+s*point a b := by unfold t s; field_simp; ring
  have h₁ := sumP_chord start_pos h.1 h.2 (point_nonneg n d) hx ht hs₀ he hw
  have h₂ := sumM_chord start_pos k.1 k.2 hd hb hs' hx ht hs₀ he hw
  apply (h.passing_le k hy).trans
  have hch : chord (point n d) (point a b) u v x = t*u+s*v := by
    unfold chord t s
    ring
  rw [hch]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left hu ht)
    (mul_le_mul_of_nonneg_left hv hs₀))
  unfold totalJ
  linarith only [h₁,h₂,congrArg (fun z => z*((overhead:ℝ)/(H*B:ℝ))) he]

end WeightedHilbert.Tab.IntCheck
