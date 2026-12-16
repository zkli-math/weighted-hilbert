import WeightedHilbert.OptimalVector

/-!
# The slopes depend continuously on the parameter

A small residual gives a small error in every coordinate, by
the lower bound on Q. Two applications of the supporting-line
inequality then give the derivative of the curve.
-/
noncomputable section
open Filter Topology
namespace WeightedHilbert.Mixture
open Regular

variable {n : ℕ} {a μ : ℝ}

theorem vector_continuous (hn : n = 42 ∨ n = 43) (h : TestPoint a) :
    ContinuousAt (vector n) a := by
  have hc : ContinuousAt (curve n) a :=
    (curve_continuous (by omega : 0 < n)).continuousAt (Ioi_mem_nhds h.pos)
  let D (t : ℝ) := (1:Fin n → ℂ) - Q n t (curve n t) (vector n a)
  have hd : ContinuousAt D a := by
    apply continuousAt_pi.mpr
    intro i
    simp only [D, Pi.sub_apply, Q_apply]
    exact continuousAt_const.sub (((Complex.continuous_ofReal.continuousAt.comp
      (hc.sub (continuousAt_id.mul continuousAt_const))).mul continuousAt_const).sub
      continuousAt_const)
  have hd0 : D a = 0 := by rw [show D a = 1 - _ from rfl,solves hn h,sub_self]
  let G (t : ℝ) := (10^6:ℝ)^2 * ∑ i, mass (D t) i
  have hg : ContinuousAt G a := by
    have hsum : ContinuousAt (fun t => ∑ i, mass (D t) i) a :=
      tendsto_finset_sum _ fun i _ =>
        Complex.continuous_normSq.continuousAt.comp (continuousAt_pi.mp hd i)
    exact continuousAt_const.mul hsum
  have hg0 : Tendsto G (𝓝 a) (𝓝 0) := by
    have ht : G a = 0 := by simp [G,hd0,mass]
    simpa only [ht] using hg.tendsto
  apply continuousAt_pi.mpr
  intro i
  have ht : Tendsto (fun t => mass (vector n t - vector n a) i) (𝓝 a) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun t => mass_nonneg _ i) _ hg0
    filter_upwards [h.near] with t ht
    have hc' := Q_control (by omega : 33 ≤ n) (by omega) ht (vector n t - vector n a)
    rw [regularLevel,if_pos hn,map_sub,solves hn ht] at hc'
    have h₁ := Finset.single_le_sum (f := mass (vector n t - vector n a))
      (fun j _ => mass_nonneg _ j) (Finset.mem_univ i)
    unfold G D
    linarith only [h₁,hc']
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [mass,Pi.sub_apply,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_zero] using ht.sqrt

theorem speed_continuous (hn : n = 42 ∨ n = 43) (h : TestPoint a) :
    ContinuousAt (speed n) a := by
  have hv := vector_continuous hn h
  have h₁ : ContinuousAt (fun t => diag n (vector n t)) a := by
    exact tendsto_finset_sum _ fun i _ =>
      tendsto_const_nhds.mul (Complex.continuous_normSq.continuousAt.comp (continuousAt_pi.mp hv i))
  have h₂ : ContinuousAt (total n) a := by
    exact tendsto_finset_sum _ fun i _ =>
      Complex.continuous_normSq.continuousAt.comp (continuousAt_pi.mp hv i)
  exact (h₁.sub continuousAt_const).div h₂ (total_pos hn h).ne'

theorem derivative_at (hn : n = 42 ∨ n = 43) (h : TestPoint a) :
    HasDerivAt (curve n) (speed n a) a := by
  have hs : Tendsto (speed n) (𝓝[≠] a) (𝓝 (speed n a)) :=
    (speed_continuous hn h).tendsto.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ t in 𝓝[≠] a,
      min (speed n a) (speed n t) ≤ slope (curve n) a t ∧
        slope (curve n) a t ≤ max (speed n a) (speed n t) := by
    filter_upwards [h.near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hne
    have ha := support hn h ht.pos
    have hb := support hn ht h.pos
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (show t ≠ a from hne) with hl|hr
    · refine ⟨(min_le_right _ _).trans ((le_div_iff_of_neg (sub_neg.mpr hl)).mpr ?_),
        le_trans ((div_le_iff_of_neg (sub_neg.mpr hl)).mpr ?_) (le_max_left _ _)⟩ <;>
        linarith only [ha,hb]
    · refine ⟨(min_le_left _ _).trans ((le_div_iff₀ (sub_pos.mpr hr)).mpr ?_),
        le_trans ((div_le_iff₀ (sub_pos.mpr hr)).mpr ?_) (le_max_right _ _)⟩ <;>
        linarith only [ha,hb]
  have hc : Tendsto (fun _ : ℝ => speed n a) (𝓝[≠] a) (𝓝 (speed n a)) := tendsto_const_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [min_self] using hc.min hs) (by simpa only [max_self] using hc.max hs)
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

theorem derivative (hn : n = 42 ∨ n = 43) (h : Crossing a μ) :
    HasDerivAt (curve n) (speed n a) a := derivative_at hn h.test

end WeightedHilbert.Mixture
