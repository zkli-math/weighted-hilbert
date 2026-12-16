import WeightedHilbert.RateInsertScale

/-!
# One quantitative round

This proves the growth, sign, total error and point count estimates in
the last part of Section 11 from the estimates on a single packet. The
configuration is arbitrary. In particular, no global bound on its
diameter or the ratio of the old radii is required.
-/
noncomputable section
namespace WeightedHilbert.Rate
open Insertion Set Metric MeasureTheory Filter

namespace Insert

variable {X Y : State} {m k : ℕ} {a μ C : ℝ} {up : Bool}

def constant (C a : ℝ) := 512 * C + C * (1+a)

lemma constant_lower (hC : 1 ≤ C) (ha : 0 ≤ a) : 512 * C ≤ constant C a := by
  rw [constant]
  exact le_add_of_nonneg_right (by positivity)

theorem step (ha : 0 ≤ a) (hp : Packet a μ C k up Y) (hC : 1 ≤ C)
    (hk : 2*C^2 + 300 ≤ R k) (hkm : k ≤ m) (hw : 0 < wt X)
    (hold : wt X / (R m)^4 < X.V) :
    Step a μ (constant C a) k m up X
      (enlarged (cells_packing hw (width_pos k) (mesh m)) hp.inside) := by
  let p := cells (mesh m) hw (width_pos k)
  let q := factor p
  let d := distortion (mesh m)
  let pack := cells_packing hw (width_pos k) (mesh m)
  let Z := enlarged pack hp.inside
  let L := spanLength Y.family.x Y.family.b
  let U := windowV Y (width k)
  have hq : 0 ≤ q := factor_nn p
  have hC0 : 0 < C := by linarith
  have hg : 0 ≤ Rate.gain k := div_nonneg (Nat.cast_nonneg _) (R_pos _).le
  have hv : 0 ≤ X.V := exterior_nonneg _ _ X.family.nn
  have hD := constant_lower hC ha
  have hD₂ : 2*C ≤ constant C a := by linarith only [hC,hD]
  have hDC : C ≤ constant C a := by linarith only [hC,hD]
  have hwt : wt Z - wt X = q * wt Y := wt_enlarged pack hp.inside
  have hw' := mul_nonneg hq hp.pos.le
  have hlo : q * (U-d*L) ≤ Z.V-X.V := exterior_lower pack hp.inside
  have hhi : Z.V-X.V ≤ q * (Y.V-L) := exterior_upper pack hp.inside
  change Step a μ (constant C a) k m up X Z
  constructor
  · rw [hwt]
    apply le_trans _ (mul_le_mul_of_nonneg_right hD hw')
    have hcov : X.V ≤ 512 * width k * q := available hw hold k
    linarith only [mul_le_mul_of_nonneg_left hcov hg,
      mul_le_mul_of_nonneg_left hp.lower hq]
  · rw [hwt]
    apply le_trans _ (mul_le_mul_of_nonneg_right hDC (mul_nonneg hg hv))
    have hb : 2 * width k * q ≤ X.V := factor_upper pack (width_pos k)
    linarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg hC0.le hg),
      mul_le_mul_of_nonneg_left hp.upper hq,hw']
  · intro hup
    rw [hwt]
    have hr : wt Y ≤ C * (U-L) := hp.rise hup
    have hsmall : C * ((d-1) * L) ≤ wt Y/2 := length_small hp hC hk hkm
    have hs : wt Y ≤ 2*C * (U-d*L) := by linarith only [hr,hsmall]
    have he : q * wt Y ≤ 2*C * (Z.V-X.V) := by
      linarith only [mul_le_mul_of_nonneg_left hs hq,mul_le_mul_of_nonneg_left hlo hC0.le]
    exact he.trans (mul_le_mul_of_nonneg_right hD₂
      (nonneg_of_mul_nonneg_right (hw'.trans he) (by positivity)))
  · intro hdown
    rw [hwt]
    have hr : wt Y ≤ C * (L-Y.V) := hp.fall hdown
    have he : q * wt Y ≤ C * (X.V-Z.V) := by
      linarith only [mul_le_mul_of_nonneg_left hr hq,mul_le_mul_of_nonneg_left hhi hC0.le]
    exact he.trans (mul_le_mul_of_nonneg_right hDC
      (nonneg_of_mul_nonneg_right (hw'.trans he) hC0))
  · rw [hwt]
    apply le_trans _ (mul_le_mul_of_nonneg_right hD₂ hw')
    rw [abs_le]
    have hu : 0 ≤ U := windowV_nn _ _
    have hl : 0 ≤ L := length_nn _
    have hL : d * L ≤ 2 * (C * wt Y) :=
      mul_le_mul (distortion_range m).2 hp.length hl (by norm_num)
    have hy : Y.V ≤ 2 * wt Y := exterior_le Y.family.adm Y.family.nn
    constructor
    · linarith only [hlo, mul_nonneg hq hu, mul_le_mul_of_nonneg_left hL hq]
    · linarith only [hhi, mul_nonneg hq hl, mul_le_mul_of_nonneg_left hy hq,
        mul_le_mul_of_nonneg_right hC hw']
  · rw [hwt]
    apply le_trans (deficit_gain pack hp.inside ha μ)
    have hde : (d-1)*L ≤ C/(R k)^4 * wt Y := length_error hp hkm
    have he : μ * wt Y - (∫ z in closedBall 0 (width k), Y.family.score a 1 1 z) ≤
        C/(R k)^4 * wt Y := by linarith only [hp.cost]
    have hx := add_le_add he (mul_le_mul_of_nonneg_left hde ha)
    apply le_trans (mul_le_mul_of_nonneg_left hx hq)
    have hconst : C*(1+a) ≤ constant C a :=
      le_add_of_nonneg_left (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hconst (by positivity : 0 ≤ (R k)^4)) hw')
    exact le_of_eq (by ring)
  · exact count_round hp hC hk hkm hw

end Insert

/-- The packet hypotheses imply a uniform insertion step for all old states
and all sufficiently large dyadic parameters k ≤ m. -/
theorem steps_of_packets {a μ : ℝ} (ha : 0 ≤ a) (hp : Packets a μ) : Steps a μ := by
  obtain ⟨C,hC,hp⟩ := hp
  refine ⟨Insert.constant C a, (show 1 ≤ 512*C by linarith).trans
    (Insert.constant_lower hC ha), ?_⟩
  have hR : Tendsto R atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [hp, hR.eventually (eventually_ge_atTop (2*C^2+300))] with k hk hr
  intro m hkm up X hw hold
  obtain ⟨Y,hY⟩ := hk up
  exact ⟨_, Insert.step ha hY hC hr hkm hw hold⟩

end WeightedHilbert.Rate
