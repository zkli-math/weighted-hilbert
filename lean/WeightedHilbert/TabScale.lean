import WeightedHilbert.TabSlide

/-!
# Common scaling of the table

Only the prices and profiles are multiplied by κ. At κ ≥ 1 the
nonnegative stopping and passing integrals can be kept unchanged.
The tabulated slope corrections are zero.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Tab
open Strings Stopping

def scaleRay (κ : ℝ) (s : Ray) : Ray :=
  { s with P := fun z => κ*s.P z, T := κ*s.T }

variable {s t tb : Ray} {E : Ends} {a b : Label} {κ c p q u : ℝ}

theorem A_nonneg (hs : Good s p) : 0 ≤ A s p := by
  apply integral_nonneg_of_ae
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_
  exact div_nonneg (F_nonneg (hs.k_pos v hv)) (sq_nonneg _)

theorem scale_good (hκ : 1 ≤ κ) (hs : Good s p) : Good (scaleRay κ s) p :=
  ⟨hs.ratio,hs.R_nonneg,hs.k_pos,fun z hz =>
    mul_pos (zero_lt_one.trans_le hκ) (hs.P_pos z hz),hs.K_int,hs.R_meas,hs.A_int,
    hs.ξ_nonneg,hs.ξ_bound⟩

theorem scale_slope (hκ : 1 ≤ κ) (hs : Slope s) (he : s.ξ = 0) :
    Slope (scaleRay κ s) := by
  intro x y hx hxy hy
  have h := hs x y hx hxy hy
  simp only [scaleRay,he,zero_mul] at h ⊢
  linarith only [mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hκ) h]

theorem scale_budget (hκ : 1 ≤ κ) (hc : κ*T₀ ≤ Real.pi*c) (hs : s.T+t.T ≤ 2*T₀) :
    (scaleRay κ s).T+(scaleRay κ t).T ≤ 2*Real.pi*c := by
  simp only [scaleRay]
  linarith only [hc,mul_le_mul_of_nonneg_left hs (zero_le_one.trans hκ)]

theorem scale_outward (hκ : 1 ≤ κ) (hs : Good s 1) (he : Outward E a s) :
    Outward (scaleEnds κ E) a (scaleRay κ s) := by
  refine ⟨he.R_zero,he.ξ_zero,fun z hz => congrArg (κ*·) (he.profile z hz),?_⟩
  change κ*E.M a ≤ κ*s.T - A s 1
  linarith only [mul_le_mul_of_nonneg_left he.reserve (zero_le_one.trans hκ),
    le_mul_of_one_le_left (A_nonneg hs) hκ]

theorem scale_B (hκ : 1 ≤ κ) (ht : Good t 1) (hb : Good tb q) {y : ℝ} (hy : 0 ≤ y) :
    B (scaleRay κ t) (scaleRay κ tb) y q ≤ κ*B t tb y q := by
  change y*J t tb y q + 1/(1+y)*(κ*t.P (y/(1+y))) ≤ _
  unfold B
  linarith only [le_mul_of_one_le_left (mul_nonneg hy (J_nonneg ht hb y)) hκ]

theorem scale_first (hκ : 1 ≤ κ) (hs : Good s p) (ht : Good t 1)
    (hb : Good tb q) (hf : First s t tb p q) :
    First (scaleRay κ s) (scaleRay κ t) (scaleRay κ tb) p q := by
  change A s p + p*B (scaleRay κ t) (scaleRay κ tb) q q ≤ κ*s.T
  unfold First at hf
  linarith only [mul_le_mul_of_nonneg_left hf (zero_le_one.trans hκ),
    le_mul_of_one_le_left (A_nonneg hs) hκ,
    mul_le_mul_of_nonneg_left (scale_B hκ ht hb hb.ratio.1.le) hs.ratio.1.le]

private theorem scale_cont (hκ : 1 ≤ κ) (ht : Good t 1) (hb : Good tb q)
    (hu : u ∈ Ioo (0 : ℝ) 1) {z r : ℝ}
    (h : (1-u)*B t tb (q*u) q ≤ (1-z)*r) :
    (1-u)*B (scaleRay κ t) (scaleRay κ tb) (q*u) q ≤ (1-z)*(κ*r) := by
  have hs := scale_B hκ ht hb (mul_pos hb.ratio.1 hu.1).le
  linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hu.2.le),
    mul_le_mul_of_nonneg_left h (zero_le_one.trans hκ)]

theorem scale_slide (hκ : 1 ≤ κ) (ht : Good t 1) (hb : Good tb q)
    (hf : Slide s t tb p q) :
    Slide (scaleRay κ s) (scaleRay κ t) (scaleRay κ tb) p q := by
  intro u hu hw
  obtain ⟨z,hz,h⟩ := hf u hu hw
  exact ⟨z,hz,scale_cont hκ ht hb hu h⟩

private theorem across_ratios (h : Across a b p q) :
    0 < p ∧ q ∈ Ioc (0 : ℝ) 1 := by
  rcases h with ⟨_,_,rfl,hq⟩|⟨_,_,rfl,hp⟩|⟨_,_,rfl,hq⟩|⟨_,_,rfl,hp⟩
  · exact ⟨zero_lt_one,hq.1,hq.2.trans sigma_lt_one.le⟩
  · exact ⟨hp.1,zero_lt_one,le_rfl⟩
  · exact ⟨zero_lt_one,sigma_pos.trans_le hq.1,hq.2.trans rho_lt_one.le⟩
  · exact ⟨sigma_pos.trans_le hp.1,zero_lt_one,le_rfl⟩

theorem scale_entry (hκ : 1 ≤ κ) (ht : Good t 1) (hb : Good tb 1)
    (he : Outward E b tb) (hf : Entry E b t tb) :
    Entry (scaleEnds κ E) b (scaleRay κ t) (scaleRay κ tb) := by
  intro a p q ha
  obtain ⟨hp,hq⟩ := across_ratios ha
  have htb := he.good hb hq
  obtain ⟨hc,hd⟩ := hf a p q ha
  constructor
  · change _ ≤ κ*E.M a
    linarith only [mul_le_mul_of_nonneg_left hc (zero_le_one.trans hκ),
      mul_le_mul_of_nonneg_left (scale_B hκ ht htb hq.1.le) hp.le]
  · intro u hu hw
    obtain ⟨z,hz,h⟩ := hd u hu hw
    exact ⟨z,hz,scale_cont hκ ht htb hu h⟩

end WeightedHilbert.Tab
