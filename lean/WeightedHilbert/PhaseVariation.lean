import WeightedHilbert.Identities
/-!
# Maximizing the phases

Section 2. The simultaneous change of phases factors the difference of
the Hilbert forms. Its two signs give the boundary identity.
-/
noncomputable section
open MeasureTheory ComplexConjugate Filter Topology
open scoped BigOperators
namespace WeightedHilbert.Phase
variable {ι : Type} [Fintype ι]

/-- Compactness of the product of the prescribed circles. -/
theorem phaseMaximum : PhaseMaximum := by
  intro I inst x m hm r
  let s : Set (I → ℂ) := {u | ∀ i, u i ∈ Metric.sphere (0 : ℂ) (Real.sqrt (m i))}
  have hc : IsCompact s := isCompact_pi_infinite (fun i => isCompact_sphere _ _)
  have hmem (u : I → ℂ) : u ∈ s ↔ mass u = m := by
    change (∀ i, u i ∈ Metric.sphere (0 : ℂ) (Real.sqrt (m i))) ↔ _
    simp only [Metric.mem_sphere, dist_zero_right, funext_iff, mass,
      Complex.normSq_eq_norm_sq]
    constructor
    · intro h i
      rw [h i, Real.sq_sqrt (hm i)]
    · intro h i
      rw [← h i, Real.sqrt_sq (norm_nonneg _)]
  have hn : s.Nonempty := by
    refine ⟨fun i => (Real.sqrt (m i) : ℂ), ?_⟩
    intro i
    simp [Complex.norm_real, Real.norm_eq_abs]
  have hcont : Continuous (phase x r) := by
    unfold phase H cForm
    simp only [div_eq_mul_inv]
    fun_prop
  obtain ⟨u, hu, hu'⟩ := hc.exists_isMaxOn hn hcont.continuousOn
  refine ⟨u, (hmem u).mp hu, ?_⟩
  intro v hv
  exact hu' ((hmem v).mpr (hv.trans ((hmem u).mp hu)))

def residue (x : ι → ℝ) (u : ι → ℂ) (z : ℂ) (i : ι) : ℂ :=
  u i / (z - (x i : ℂ))

def rotate (x : ι → ℝ) (u : ι → ℂ) (z : ℂ) (i : ι) : ℂ :=
  (conj z - (x i : ℂ)) * residue x u z i

lemma offReal_sub_ne {z : ℂ} (hz : z.im ≠ 0) (a : ℝ) : z - (a : ℂ) ≠ 0 := by
  intro he
  apply hz
  rw [sub_eq_zero.mp he, Complex.ofReal_im]

omit [Fintype ι] in
lemma undo_residue (x : ι → ℝ) (u : ι → ℂ) {z : ℂ} (hz : z.im ≠ 0) (i : ι) :
    (z - (x i : ℂ)) * residue x u z i = u i := by
  exact mul_div_cancel₀ _ (offReal_sub_ne hz (x i))

omit [Fintype ι] in
lemma mass_rotate (x : ι → ℝ) (u : ι → ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    mass (rotate x u z) = mass u := by
  funext i
  unfold mass rotate
  rw [Complex.normSq_mul, show conj z - (x i : ℂ) = conj (z - x i) by simp,
    Complex.normSq_conj, ← Complex.normSq_mul, undo_residue x u hz]

private lemma difference_pair {z a b w v : ℂ} (ha : conj a = a)
    (hab : a ≠ b) :
    Complex.I * conj ((conj z - a) * w) * ((conj z - b) * v) / (a - b)
      - Complex.I * conj ((z - a) * w) * ((z - b) * v) / (a - b)
      = -(↑(2 * z.im) : ℂ) * (conj w * v) := by
  rw [← sub_div, div_eq_iff (sub_ne_zero.mpr hab)]
  simp only [map_mul, map_sub, starRingEnd_self_apply, ha]
  calc
    _ = Complex.I * (z - conj z) * (a - b) * (conj w * v) := by ring
    _ = _ := by
      rw [Complex.sub_conj, mul_left_comm Complex.I, Complex.I_mul_I]
      ring

private lemma cForm_difference {x : ι → ℝ} (hx : Function.Injective x) (u : ι → ℂ)
    {z : ℂ} (hz : z.im ≠ 0) :
    cForm x (rotate x u z) - cForm x u =
      (↑(2 * z.im) : ℂ) * ((↑(∑ i, Complex.normSq (residue x u z i)) : ℂ) -
        ↑(Complex.normSq (∑ i, residue x u z i))) := by
  classical
  let w := residue x u z
  have hpair (i j : ι) :
      Complex.I * conj (rotate x u z i) * rotate x u z j / ((x i - x j : ℝ) : ℂ)
        - Complex.I * conj (u i) * u j / ((x i - x j : ℝ) : ℂ) =
        (↑(2 * z.im) : ℂ) * ((if i = j then ↑(Complex.normSq (w i)) else (0 : ℂ)) -
          conj (w i) * w j) := by
    by_cases e : i = j
    · subst j
      simp [Complex.normSq_eq_conj_mul_self]
    · simp only [if_neg e, zero_sub, mul_neg, Complex.ofReal_sub]
      have hn : (x i : ℂ) ≠ x j := Complex.ofReal_injective.ne (hx.ne e)
      have h := difference_pair (z := z) (w := w i) (v := w j)
        (Complex.conj_ofReal (x i)) hn
      unfold w at h
      rw [undo_residue x u hz, undo_residue x u hz, neg_mul] at h
      exact h
  unfold cForm
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, hpair]
  change _ = (↑(2 * z.im) : ℂ) *
    ((↑(∑ i, Complex.normSq (w i)) : ℂ) - ↑(Complex.normSq (∑ i, w i)))
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, ← Finset.sum_mul, ← map_sum, Complex.ofReal_sum,
    Complex.normSq_eq_conj_mul_self]

private lemma linear_difference (x : ι → ℝ) (u : ι → ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    ∑ i, rotate x u z i =
      ∑ i, u i - (↑(2 * z.im) : ℂ) * Complex.I * ∑ i, residue x u z i := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Complex.sub_conj]
  apply Finset.sum_congr rfl
  intro i _
  unfold rotate
  conv_rhs => lhs; rw [← undo_residue x u hz i]
  ring

/-- Simultaneous phase variation with its full diagonal contribution. -/
theorem variation {x : ι → ℝ} (hx : Function.Injective x) (u : ι → ℂ) (r : ℝ)
    {z : ℂ} (hz : z.im ≠ 0) :
    phase x r (rotate x u z) - phase x r u =
      2 * z.im * (r ^ 2 + (∑ i, Complex.normSq (residue x u z i)) -
        Complex.normSq (cauchy x u r z)) := by
  have h := congrArg Complex.re (cForm_difference hx u hz)
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
    zero_mul, sub_zero] at h
  unfold phase H
  rw [linear_difference x u hz, ← sub_add_sub_comm, h]
  change _ = 2 * z.im * (r ^ 2 + (∑ i, Complex.normSq (residue x u z i)) -
    Complex.normSq ((r : ℂ) + Complex.I * ∑ i, residue x u z i))
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
    Complex.normSq_apply]
  ring

/-- The expression in parentheses in the phase variation. -/
def defect (x : ι → ℝ) (u : ι → ℂ) (r : ℝ) (z : ℂ) : ℝ :=
  r ^ 2 + (∑ i, Complex.normSq (residue x u z i)) - Complex.normSq (cauchy x u r z)

lemma defect_sign {x : ι → ℝ} (hx : Function.Injective x) {u : ι → ℂ} {r : ℝ}
    (hm : IsPhaseMax x r u) {z : ℂ} (hz : z.im ≠ 0) :
    2 * z.im * defect x u r z ≤ 0 := by
  unfold defect
  rw [← variation hx u r hz]
  exact sub_nonpos.mpr (hm _ (mass_rotate x u hz))

/-- A nontrivial maximizing Cauchy sum has no zero above the axis. -/
theorem upper_ne_zero {x : ι → ℝ} (hx : Function.Injective x) {u : ι → ℂ} {r : ℝ}
    (hm : IsPhaseMax x r u) (hne : r ≠ 0 ∨ ∃ i, u i ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    cauchy x u r z ≠ 0 := by
  intro hc
  have h := nonpos_of_mul_nonpos_right (defect_sign hx hm hz.ne') (by positivity)
  unfold defect at h
  rw [hc, map_zero, sub_zero] at h
  have hn (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ Complex.normSq (residue x u z i) :=
    Complex.normSq_nonneg _
  rcases hne with hr | ⟨i, hi⟩
  · exact (not_lt_of_ge h) (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr)
      (Finset.sum_nonneg hn))
  · apply not_lt_of_ge h
    refine add_pos_of_nonneg_of_pos (sq_nonneg _) (Finset.sum_pos' hn ⟨i,
      Finset.mem_univ i, Complex.normSq_pos.mpr ?_⟩)
    exact div_ne_zero hi (offReal_sub_ne hz.ne' _)

lemma defect_continuousAt (x : ι → ℝ) (u : ι → ℂ) (r a : ℝ) (ha : ∀ i, a ≠ x i) :
    ContinuousAt (defect x u r) (a : ℂ) := by
  have hn (i : ι) : (a : ℂ) - x i ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_injective.ne (ha i))
  unfold defect residue cauchy
  fun_prop (disch := exact hn _)

/-- Taking the boundary value from the two half-planes gives equality. -/
theorem boundary {x : ι → ℝ} (hx : Function.Injective x) {u : ι → ℂ} {r : ℝ}
    (hm : IsPhaseMax x r u) {a : ℝ} (ha : ∀ i, a ≠ x i) :
    Complex.normSq (cauchy x u r a) = r ^ 2 + density x (mass u) a := by
  let z : ℝ → ℂ := fun t => (a : ℂ) + t * Complex.I
  have him (t : ℝ) : (z t).im = t := by simp [z]
  have hz : Tendsto z (𝓝 0) (𝓝 (a : ℂ)) := by
    simpa [z] using (show Continuous z by unfold z; fun_prop).tendsto 0
  have ht : Tendsto (fun t => defect x u r (z t)) (𝓝 0) (𝓝 (defect x u r a)) :=
    (defect_continuousAt x u r a ha).tendsto.comp hz
  have hs (t : ℝ) (ht' : t ≠ 0) : 2 * t * defect x u r (z t) ≤ 0 := by
    simpa only [him] using defect_sign hx hm (z := z t) (by rw [him]; exact ht')
  have hzero : defect x u r a = 0 := by
    apply le_antisymm
    · apply le_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
      filter_upwards [self_mem_nhdsWithin] with t h
      exact nonpos_of_mul_nonpos_right (hs t (ne_of_gt h)) (mul_pos (by norm_num) h)
    · apply ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Set.Iio (0 : ℝ))))
      filter_upwards [self_mem_nhdsWithin] with t h
      exact nonneg_of_mul_nonpos_right (hs t (ne_of_lt h)) (mul_neg_of_pos_of_neg (by norm_num) h)
  unfold defect at hzero
  rw [← sub_eq_zero.mp hzero]
  simp only [residue, density, pole, mass, Complex.normSq_div, ← Complex.ofReal_sub,
    Complex.normSq_ofReal, sq]

end WeightedHilbert.Phase
