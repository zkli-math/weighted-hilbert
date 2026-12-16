import WeightedHilbert.Exterior
import WeightedHilbert.InsertionGain

/-!
# Integrating the gain

The affine change of variables uses translation invariance and the scaling
of Lebesgue measure. The lower bound for each finite packing is uniform
in the number and the sizes of its intervals.
-/

noncomputable section
open Set Filter MeasureTheory Metric
namespace WeightedHilbert.Insertion

variable {I J T : Type} [Fintype I] [Fintype J]

namespace Family

variable (X : Family I)

private theorem integrable_off :
    Integrable ((occupied X.x X.b)ᶜ.indicator (density X.x X.m)) :=
  (density_integrableOn_exterior X.adm X.m).integrable_indicator
    (occupied_measurable X.x X.b).compl

private theorem integrable_charge (d : ℝ) :
    Integrable ((occupied X.x X.b).indicator (fun _ => d)) :=
  (integrableOn_const (μ := volume) (C := d)
    (occupied_bounded X.x X.b).measure_lt_top.ne).integrable_indicator
    (occupied_measurable X.x X.b)

theorem integrable_balance (d : ℝ) : Integrable (X.balance d) :=
  X.integrable_off.sub (X.integrable_charge d)

theorem integral_balance (d : ℝ) :
    (∫ z, X.balance d z) = exterior X.x X.b X.m - d * spanLength X.x X.b := by
  unfold balance
  rw [integral_sub X.integrable_off (X.integrable_charge d),
    integral_indicator (occupied_measurable X.x X.b).compl,
    integral_indicator (occupied_measurable X.x X.b), setIntegral_const,
    smul_eq_mul, mul_comm _ d]
  rfl

variable (hid : PhaseIdentity) (hmax : PhaseMaximum)
include hid hmax

theorem integrable_score (a d : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (X.score a q d) :=
  ((entropy_integrable hid hmax X.adm.injective X.nn hq).div_const _).add
    ((X.integrable_balance d).const_mul a)

theorem integral_score (a d : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    (∫ z, X.score a q d z) =
      energy X.x X.m q + a * (exterior X.x X.b X.m - d * spanLength X.x X.b) := by
  unfold score
  rw [integral_add ((entropy_integrable hid hmax X.adm.injective X.nn hq).div_const _)
    ((X.integrable_balance d).const_mul a), integral_div, integral_const_mul,
    X.integral_balance]
  rfl

theorem integral_score_zero (a : ℝ) :
    (∫ z, X.score a 0 0 z) = energy X.x X.m 0 + a * exterior X.x X.b X.m := by
  rw [X.integral_score hid hmax a 0 (le_refl 0), zero_mul, sub_zero]

end Family

namespace Cell

theorem integrable_contribution (p : Cell) (R : ℝ) {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (p.contribution R f) :=
  (((hf.indicator (measurableSet_closedBall (x := (0 : ℝ)) (ε := R))).comp_div
    p.scale_pos.ne').comp_sub_right p.center).const_mul p.level

theorem integral_contribution (p : Cell) (R : ℝ) (f : ℝ → ℝ) :
    (∫ z, p.contribution R f z) =
      p.scale * p.level * ∫ z in closedBall 0 R, f z := by
  let g := (closedBall 0 R).indicator f
  change (∫ z, p.level * g ((z - p.center) / p.scale)) = _
  rw [integral_const_mul, integral_sub_right_eq_self (fun z => g (z / p.scale)) p.center,
    Measure.integral_comp_div g p.scale, abs_of_pos p.scale_pos, smul_eq_mul]
  unfold g
  rw [integral_indicator measurableSet_closedBall]
  ring

end Cell

/-- An allowance need not be a fixed multiple of the weight. All we
need is the rule for adding the costs of the inserted copies. -/
structure Allowances where
  permits : ∀ {I : Type} [Fintype I], Family I → ℝ → Prop
  insert : ∀ {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    {X : Family I} {Y : Family J} {C D R d : ℝ} {p : T → Cell}
    (pack : Packing X R d p) (hy : occupied Y.x Y.b ⊆ closedBall 0 R),
    permits X C → permits Y D →
    permits (pack.insertAll Y hy) (C + ∑ i, (p i).scale*(p i).level*D)

/-- The allowed coefficient of the exterior integral at zero background. -/
def Valid (a : ℝ) (P : Allowances) : Prop :=
  ∀ {I : Type} [Fintype I] (X : Family I) {C : ℝ}, P.permits X C →
    energy X.x X.m 0 + a * exterior X.x X.b X.m ≤ C

namespace Packing

variable [Fintype T] {X : Family I} {p : T → Cell} {R d : ℝ}
    (pack : Packing X R d p) (Y : Family J) (hy : occupied Y.x Y.b ⊆ closedBall 0 R)

include pack in
omit [Fintype T] in
theorem integral_density_le (i : T) (hR : 0 < R) :
    (∫ z in (p i).region R, density X.x X.m z) ≤
      (2 * R * d) * ((p i).scale * (p i).level) := by
  have hi := (density_integrableOn_exterior X.adm X.m).mono_set (pack.outside i)
  have hb : IntegrableOn (fun _ => d * (p i).level) ((p i).region R) := by
    exact integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  apply le_trans (setIntegral_mono_on hi hb measurableSet_closedBall
      (fun z hz => (pack.bounds i z hz).2))
  rw [setIntegral_const, Cell.region,
    Real.volume_real_closedBall (mul_pos (p i).scale_pos hR).le, smul_eq_mul]
  exact le_of_eq (by ring)

variable (hid : PhaseIdentity) (hmax : PhaseMaximum)
include hid hmax

theorem integral_insertAll {a : ℝ} (ha : 0 ≤ a) :
    energy X.x X.m 0 + a * exterior X.x X.b X.m +
      ∑ i, (p i).scale * (p i).level * (∫ z in closedBall 0 R, Y.score a 1 d z) ≤
    energy (pack.insertAll Y hy).x (pack.insertAll Y hy).m 0 +
      a * exterior (pack.insertAll Y hy).x (pack.insertAll Y hy).b
        (pack.insertAll Y hy).m := by
  let g := fun i : T => (p i).contribution R (Y.score a 1 d)
  have hg : ∀ i ∈ Finset.univ, Integrable (g i) :=
    fun i _ => (p i).integrable_contribution R (Y.integrable_score hid hmax a d zero_le_one)
  have hx := X.integrable_score hid hmax a 0 (le_refl 0)
  have hg' := integrable_finset_sum Finset.univ hg
  have hw := (pack.insertAll Y hy).integrable_score hid hmax a 0 (le_refl 0)
  have h := integral_mono (hx.add hg') hw (pack.score_insertAll Y hy ha)
  change (∫ z, X.score a 0 0 z + ∑ i, g i z) ≤
    (∫ z, (pack.insertAll Y hy).score a 0 0 z) at h
  rw [integral_add hx hg', integral_finset_sum Finset.univ hg,
    X.integral_score_zero hid hmax a, Family.integral_score_zero _ hid hmax a] at h
  simpa only [g, Cell.integral_contribution] using h

include pack hy in
theorem bound_finite {a k C D : ℝ} {P : Allowances} (ha : 0 ≤ a) (valid : Valid a P)
    (hc : P.permits X C) (hd : P.permits Y D) (hR : 0 < R) (hk : 0 ≤ k)
    (hgap : k * (2 * R * d) = (∫ z in closedBall 0 R, Y.score a 1 d z) - D) :
    k * (∑ i, ∫ z in (p i).region R, density X.x X.m z) ≤
      C - (energy X.x X.m 0 + a * exterior X.x X.b X.m) := by
  have h := (pack.integral_insertAll Y hy hid hmax ha).trans (valid _ (P.insert pack hy hc hd))
  rw [Finset.mul_sum]
  let v := ∫ z in closedBall 0 R, Y.score a 1 d z
  calc
    _ ≤ ∑ i, ((p i).scale * (p i).level * v - (p i).scale * (p i).level * D) := by
      apply Finset.sum_le_sum
      intro i _
      apply le_trans (mul_le_mul_of_nonneg_left (pack.integral_density_le i hR) hk)
      rw [← mul_assoc, hgap]
      unfold v
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [Finset.sum_sub_distrib]
      unfold v
      linarith

end Packing

end WeightedHilbert.Insertion
