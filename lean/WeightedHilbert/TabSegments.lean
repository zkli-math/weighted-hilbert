import WeightedHilbert.TabData

/-!
# Reduction to the endpoints of affine pieces

The backward inequality at a fixed `y` compares an affine function of
`w` with a piecewise affine function. Intersect the piece containing
`w` with the allowed range. The two new endpoints are original knots
or points where the varying ratio reaches an endpoint.
-/
noncomputable section
open Set
namespace WeightedHilbert.Tab

variable {X : Set ℝ} {P : ℝ → ℝ} {l h : ℝ}

private theorem affine_between {a b z c d x y : ℝ}
    (ha : c+d*a ≤ x+y*a) (hb : c+d*b ≤ x+y*b) (hz : z ∈ Icc a b) :
    c+d*z ≤ x+y*z := by
  rcases le_total d y with hm|hm
  · nlinarith only [ha,mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hz.1)]
  · nlinarith only [hb,mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hz.2)]

/-- An affine lower bound on any closed subinterval of the half interval
can be checked at the two endpoints and the intervening knots. -/
theorem Pieces.affine_bound (hp : Pieces X P) {c d z : ℝ}
    (hl : 0 ≤ l) (hh : h ≤ 1/2)
    (ha : c+d*l ≤ P l) (hb : c+d*h ≤ P h)
    (hk : ∀ x ∈ X, l < x → x < h → c+d*x ≤ P x) (hz : z ∈ Icc l h) :
    c+d*z ≤ P z := by
  obtain ⟨a,haX,b,hbX,ha',hb',x,y,hxy⟩ :=
    hp z ⟨hl.trans hz.1,hz.2.trans hh⟩
  have hz' : z ∈ Icc (max a l) (min b h) :=
    ⟨max_le ha'.2 hz.1,le_min hb'.1 hz.2⟩
  have endpoint (v : ℝ) (hX : v ∈ X ∨ v = l ∨ v = h)
      (hr : v ∈ Icc l h) (hp' : v ∈ Icc a b) : c+d*v ≤ x+y*v := by
    rw [← hxy v hp']
    rcases hr.1.eq_or_lt with e|hlt
    · rwa [← e]
    rcases hr.2.eq_or_lt with e|hgt
    · rwa [e]
    exact hk v (hX.resolve_right (not_or.mpr ⟨hlt.ne',hgt.ne⟩)) hlt hgt
  rw [hxy z ⟨ha'.2,hb'.1⟩]
  refine affine_between (a := max a l) (b := min b h) ?_ ?_ hz'
  · apply endpoint _ _ ⟨le_max_right _ _,hz'.1.trans hz.2⟩
      ⟨le_max_left _ _,hz'.1.trans hb'.1⟩
    rcases max_choice a l with e|e
    · exact Or.inl (e.symm ▸ haX)
    · exact Or.inr (Or.inl e)
  · apply endpoint _ _ ⟨hz.1.trans hz'.2,min_le_right _ _⟩
      ⟨ha'.2.trans hz'.2,min_le_left _ _⟩
    rcases min_choice b h with e|e
    · exact Or.inl (e.symm ▸ hbX)
    · exact Or.inr (Or.inr e)

theorem Pieces.lower_bound (hp : Pieces X P) {d z : ℝ}
    (hl : 0 ≤ l) (hh : h ≤ 1/2) (ha : d ≤ P l) (hb : d ≤ P h)
    (hk : ∀ x ∈ X, l < x → x < h → d ≤ P x) (hz : z ∈ Icc l h) :
    d ≤ P z := by
  simpa only [zero_mul,add_zero] using hp.affine_bound (c := d) (d := 0)
    hl hh (by simpa using ha) (by simpa using hb)
    (fun x hx h₁ h₂ => by simpa using hk x hx h₁ h₂) hz

theorem Pieces.half_mem (hp : Pieces X P) : (1/2 : ℝ) ∈ X := by
  obtain ⟨_,_,b,hb,_,hbt,_⟩ := hp (1/2) ⟨by norm_num,le_rfl⟩
  rwa [← le_antisymm hbt.2 hbt.1]

/-- At each fixed y the expression including the two passing integrals
is affine in its last variable. -/
theorem upper_affine (P C₁ Cρ : ℝ → ℝ) (y : ℝ) :
    ∃ c d : ℝ, ∀ z : ℝ, upper P C₁ Cρ y z = c+d*z := by
  refine ⟨upper P C₁ Cρ y 0,-(C₁ y-Cρ y)/Stopping.ell Strings.ρ,?_⟩
  intro z
  unfold upper
  ring

theorem Row.target_affine (t tb : Row) (y : ℝ) :
    ∃ c d : ℝ, ∀ z : ℝ, t.target tb y z = c+d*z := upper_affine _ _ _ _

/-- All intermediate ratios follow from the endpoint and knot tests. -/
theorem Back.interior {U : ℝ → ℝ → ℝ} {allow q w : ℝ}
    (ht : Back X P U allow l h) (hp : Pieces X P)
    (hu : ∀ y, ∃ c d : ℝ, ∀ z : ℝ, U y z = c+d*z)
    (hl : 0 ≤ l) (hh : h ≤ 1) (hq : q ∈ Icc l h) (hq0 : 0 < q)
    (hw : w ∈ Ioc (0 : ℝ) (1/2)) :
    U (q*w) w ≤ P w := by
  let y := q*w
  have hy : 0 < y := mul_pos hq0 hw.1
  have hh0 := hq0.trans_le hq.2
  have hyh : y ≤ h*w := mul_le_mul_of_nonneg_right hq.2 hw.1.le
  have hly : l*w ≤ y := mul_le_mul_of_nonneg_right hq.1 hw.1.le
  have y1 : y ≤ 1 := by
    have ht' := mul_le_of_le_one_left hw.1.le (hq.2.trans hh)
    exact ht'.trans (hw.2.trans (by norm_num))
  have ya : y/h ≤ w := (div_le_iff₀ hh0).mpr (by rw [mul_comm]; exact hyh)
  have hy2 : y ≤ h/2 := by
    linarith only [hyh,mul_le_mul_of_nonneg_left hw.2 hh0.le]
  have at_edge (g : ℝ) (hg : g = l ∨ g = h) (hg0 : 0 < g) (hyg : y ≤ g/2) :
      U y (y/g) ≤ P (y/g) := ht.edge g hg y ⟨hy,hyg⟩
  have at_knot (z : ℝ) (hz : z ∈ X) (hr : z ∈ Icc (0 : ℝ) (1/2))
      (h₁ : l*z ≤ y) (h₂ : y ≤ h*z) : U y z ≤ P z := by
    rcases h₂.eq_or_lt with he|he
    · have e : y/h = z := (div_eq_iff hh0.ne').mpr (by rw [he,mul_comm])
      exact e ▸ at_edge h (Or.inr rfl) hh0 hy2
    rcases h₁.eq_or_lt with h'|h'
    · have hl0 : 0 < l := lt_of_le_of_ne hl fun h0 => by
        rw [← h0,zero_mul] at h'
        exact hy.ne h'
      have e : y/l = z := (div_eq_iff hl0.ne').mpr (by rw [← h',mul_comm])
      have hyl : y ≤ l/2 := by linarith only [h',mul_le_mul_of_nonneg_left hr.2 hl]
      exact e ▸ at_edge l (Or.inl rfl) hl0 hyl
    exact ht.knot z hz hr y ⟨hy,y1⟩ h' he
  let b : ℝ := if y ≤ l/2 then y/l else 1/2
  have hb : w ≤ b ∧ b ≤ 1/2 ∧ l*b ≤ y ∧ U y b ≤ P b := by
    unfold b
    split
    next hlow =>
      have hl0 : 0 < l := by linarith only [hy,hlow]
      exact ⟨(le_div_iff₀ hl0).mpr (by rw [mul_comm];exact hly),
        (div_le_iff₀ hl0).mpr (by linarith), (mul_div_cancel₀ y hl0.ne').le,
        at_edge l (Or.inl rfl) hl0 hlow⟩
    next hhigh =>
      have h₁ : l*(1/2) ≤ y := by linarith only [hhigh]
      have h₂ : y ≤ h*(1/2) := by linarith only [hy2]
      exact ⟨hw.2,le_rfl,h₁,at_knot _ hp.half_mem ⟨by norm_num,le_rfl⟩ h₁ h₂⟩
  obtain ⟨c,d,hcd⟩ := hu y
  change U y w ≤ P w
  rw [hcd]
  apply hp.affine_bound (l := y/h) (h := b) (div_nonneg hy.le hh0.le) hb.2.1
  · rw [← hcd]
    exact at_edge h (Or.inr rfl) hh0 hy2
  · rw [← hcd]
    exact hb.2.2.2
  · intro z hz hza hzb
    rw [← hcd]
    exact at_knot z hz ⟨(div_pos hy hh0).le.trans hza.le,hzb.le.trans hb.2.1⟩
      ((mul_le_mul_of_nonneg_left hzb.le hl).trans hb.2.2.1)
      (by rw [mul_comm]; exact (div_lt_iff₀ hh0).mp hza |>.le)
  · exact ⟨ya,hb.1⟩

end WeightedHilbert.Tab
