import WeightedHilbert.Strings

/-!
# Matching the two ends of a cut

The reduced entry comparisons use only the receiving list and common
boundary data. The two actual ray tests then hold across the cut.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Strings
open Stopping

theorem sigma_pos : 0 < σ := by norm_num [σ]
theorem sigma_lt_rho : σ < ρ := by norm_num [σ,ρ]
theorem rho_lt_eta : ρ < η := by norm_num [ρ,η]
theorem eta_lt_one : η < 1 := by norm_num [η]
theorem rho_lt_one : ρ < 1 := rho_lt_eta.trans eta_lt_one
theorem sigma_lt_one : σ < 1 := sigma_lt_rho.trans rho_lt_one
theorem rho_pos : 0 < ρ := sigma_pos.trans sigma_lt_rho
theorem eta_pos : 0 < η := rho_pos.trans rho_lt_eta

variable {a b : Label} {p q : ℝ} {E : Ends} {s t tb : Ray}

theorem Across.symm (h : Across a b p q) : Across b a q p := by
  rcases h with ⟨ha,hb,hp,hq⟩|⟨ha,hb,hq,hp⟩|⟨ha,hb,hp,hq⟩|⟨ha,hb,hq,hp⟩
  · exact Or.inr (Or.inl ⟨hb,ha,hp,hq⟩)
  · exact Or.inl ⟨hb,ha,hq,hp⟩
  · exact Or.inr (Or.inr (Or.inr ⟨hb,ha,hp,hq⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hb,ha,hq,hp⟩))

theorem Across.small_ne (h : Across a b p q) (ha : Small a) : p ≠ 1 := by
  rcases h with ⟨rfl,_,_,_⟩|⟨_,_,_,hp⟩|⟨rfl,_,_,_⟩|⟨_,_,_,hp⟩
  · exact absurd ha (by unfold Small; decide)
  · exact (hp.2.trans_lt sigma_lt_one).ne
  · exact absurd ha (by unfold Small; decide)
  · exact (hp.2.trans_lt rho_lt_one).ne

/-- At an actual cut the smaller ratio is positive. Equality at `σ`
selects labels 2 and 3. Equality at `ρ` is an internal gap. -/
theorem label_cut (hp : p ∈ Ioc (0 : ℝ) 1) (hq : q ∈ Ioc (0 : ℝ) 1)
    (hone : p = 1 ∨ q = 1) (hcut : min p q < ρ) :
    ∃ a b, Across a b p q := by
  rcases hone with rfl|rfl
  · rw [min_eq_right hq.2] at hcut
    rcases lt_or_ge q σ with h|h
    · exact ⟨0,1, Or.inl ⟨rfl,rfl,rfl,hq.1,h.le⟩⟩
    · exact ⟨2,3, Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,h,hcut.le⟩))⟩
  · rw [min_eq_left hp.2] at hcut
    rcases lt_or_ge p σ with h|h
    · exact ⟨1,0, Or.inr (Or.inl ⟨rfl,rfl,rfl,hp.1,h.le⟩)⟩
    · exact ⟨3,2, Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,h,hcut.le⟩))⟩

theorem Outward.k_eq (ho : Outward E a s) (p q v : ℝ) : k s p v = k s q v := by
  simp [k,ho.R_zero]

theorem Outward.A_eq (ho : Outward E a s) (p : ℝ) : A s p = A s 1 := by
  simp [A,k,ho.R_zero]

/-- The zero outward correction extends admissibility below the internal
range all the way to every positive incoming ratio. -/
theorem Outward.good (ho : Outward E a s) (hs : Good s 1) (hp : p ∈ Ioc (0 : ℝ) 1) :
    Good s p := by
  refine { hs with ratio := hp, k_pos := ?_, A_int := ?_ }
  · intro v hv
    rw [ho.k_eq p 1 v]
    exact hs.k_pos v hv
  · simp_rw [ho.k_eq p 1]
    exact hs.A_int

theorem Outward.end_cost {D : ℝ} (hD : Common E D) (ho : Outward E 0 s) :
    A s 1 ≤ s.T := by
  have h := ho.reserve
  rw [hD.M0] at h
  linarith only [h,hD.D_pos]

theorem cross_tests (hcut : Across a b p q) (hs : Good s p) (hslope : Slope s)
    (ho : Outward E a s) (he : Entry E b t tb) :
    First s t tb p q ∧ Tail s t tb p q := by
  obtain ⟨hfirst,hslide⟩ := he a p q hcut
  constructor
  · unfold First
    rw [ho.A_eq p]
    linarith only [hfirst,ho.reserve]
  · apply slide_tail hs hslope
    intro u hu hw
    obtain ⟨z,hz,h⟩ := hslide u hu hw
    refine ⟨z,hz,?_⟩
    rw [ho.profile z ⟨(w_pos hs.ratio.1 hu).le.trans hz.1,hz.2.trans hu.2.le⟩]
    exact h

private theorem B_one_nonneg (ht : Good t 1) (hb : Good tb 1) : 0 ≤ B t tb 1 1 := by
  have hj : 0 ≤ J t tb 1 1 := by
    unfold J
    apply add_nonneg
    · apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hk : 0 < t.K v := by simpa [k,ell] using ht.k_pos v hv
      exact div_nonneg hk.le (sq_nonneg _)
    · apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      exact div_nonneg (hb.k_pos v hv.1).le (sq_nonneg _)
  unfold B
  exact add_nonneg (mul_nonneg zero_le_one hj)
    (mul_nonneg (by norm_num) (ht.P_pos _ (by norm_num)).le)

private theorem w_mono {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hp : 0 < p) (hq : p ≤ q) :
    w p u ≤ w q u := by
  have hdp : 0 < 1-(1-p)*u := by nlinarith [mul_pos hp hu.1,hu.2]
  have hdq : 0 < 1-(1-q)*u := by nlinarith [mul_pos (hp.trans_le hq) hu.1,hu.2]
  unfold w
  rw [div_le_div_iff₀ hdp hdq]
  nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hq) hu.1.le) (sub_nonneg.mpr hu.2.le)]

/-- The two regular entry estimates imply all incoming comparisons at label zero. -/
theorem RegularEntry.entry (h : RegularEntry E t tb) (ht : Good t 1) (hb : Good tb 1) :
    Entry E 0 t tb := by
  intro j p q hj
  have hcase : j = 1 ∧ q = 1 ∧ p ∈ Ioc (0 : ℝ) σ := by
    rcases hj with ⟨_,e,_,_⟩|⟨rfl,_,rfl,hp⟩|⟨_,e,_,_⟩|⟨_,e,_,_⟩
    · exact absurd e (by decide)
    · exact ⟨rfl,rfl,hp⟩
    · exact absurd e (by decide)
    · exact absurd e (by decide)
  rcases hcase with ⟨rfl,rfl,hp⟩
  refine ⟨(mul_le_mul_of_nonneg_right hp.2 (B_one_nonneg ht hb)).trans h.1,?_⟩
  intro u hu _
  have hd : 0 < 1-(1-σ)*u := by nlinarith [mul_pos sigma_pos hu.1,hu.2]
  have hz : 1-w σ u = (1-u)/(1-(1-σ)*u) := by
    unfold w
    apply (eq_div_iff hd.ne').mpr
    rw [sub_mul,div_mul_cancel₀ _ hd.ne']
    ring
  refine ⟨w σ u, ⟨w_mono hu hp.1 hp.2,w_le ⟨sigma_pos,sigma_lt_one.le⟩ hu⟩,?_⟩
  rw [one_mul,hz,div_mul_eq_mul_div]
  apply (le_div_iff₀ hd).mpr
  calc
    _ = (1-u) * ((1-(1-σ)*u) * B t tb u 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.2 u ⟨hu.1,hu.2.le⟩) (sub_nonneg.mpr hu.2.le)

end WeightedHilbert.Strings
