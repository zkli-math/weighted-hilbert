import WeightedHilbert.Identities
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Basic algebra, admissible spacings, and entropy comparisons

We keep these elementary facts separate from the integration arguments.
In particular, the Hilbert sum is real before we take the absolute value.
-/
noncomputable section
open MeasureTheory ComplexConjugate
namespace WeightedHilbert

variable {ι : Type} {x b m : ι → ℝ}

theorem Admissible.injective (hb : Admissible x b) : Function.Injective x := by
  intro i j he
  by_contra hn
  have h := hb.sep i j hn
  rw [he, sub_self, abs_zero] at h
  exact (hb.pos i).not_ge h

theorem mass_nonneg (u : ι → ℂ) (i : ι) : 0 ≤ mass u i := Complex.normSq_nonneg _

@[simp] theorem mass_zero : mass (0 : ι → ℂ) = 0 := by
  ext i
  simp [mass]

@[simp] theorem mass_conj (u : ι → ℂ) : mass (fun i => conj (u i)) = mass u := by
  ext i
  exact Complex.normSq_conj _

variable [Fintype ι]

theorem cForm_real (x : ι → ℝ) (u : ι → ℂ) : (H x u : ℂ) = cForm x u := by
  apply Complex.conj_eq_iff_re.mp
  unfold cForm
  simp only [map_sum, map_div₀, map_mul, Complex.conj_I, starRingEnd_self_apply,
    Complex.conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← neg_sub (x i) (x j), Complex.ofReal_neg, div_neg, ← neg_div]
  ring

theorem cForm_norm (x : ι → ℝ) (u : ι → ℂ) : ‖cForm x u‖ = |H x u| := by
  conv_lhs => rw [← cForm_real, Complex.norm_real, Real.norm_eq_abs]

theorem H_conj (x : ι → ℝ) (u : ι → ℂ) :
    H x (fun i => conj (u i)) = - H x u := by
  have h : cForm x (fun i => conj (u i)) = -conj (cForm x u) := by
    simp only [cForm, map_sum, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Finset.sum_neg_distrib, neg_mul, neg_div, neg_neg]
  simp [H, h]

@[simp] theorem H_zero (x : ι → ℝ) : H x 0 = 0 := by simp [H, cForm]

omit [Fintype ι] in
theorem occupied_eq (x b : ι → ℝ) : occupied x b = ⋃ i, Metric.ball (x i) (b i) := by
  ext y
  simp [occupied, Metric.mem_ball, Real.dist_eq]

omit [Fintype ι] in
theorem occupied_open (x b : ι → ℝ) : IsOpen (occupied x b) := by
  rw [occupied_eq]
  exact isOpen_iUnion fun _ => Metric.isOpen_ball

omit [Fintype ι] in
theorem occupied_measurable (x b : ι → ℝ) : MeasurableSet (occupied x b) :=
  (occupied_open x b).measurableSet

theorem occupied_bounded (x b : ι → ℝ) : Bornology.IsBounded (occupied x b) := by
  rw [occupied_eq]
  exact Bornology.isBounded_iUnion.mpr fun _ => Metric.isBounded_ball

theorem density_nonneg (x : ι → ℝ) {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (y : ℝ) :
    0 ≤ density x m y :=
  Finset.sum_nonneg fun i _ => div_nonneg (hm i) (sq_nonneg _)

theorem density_continuousAt (x m : ι → ℝ) {y : ℝ} (hy : ∀ i, y ≠ x i) :
    ContinuousAt (density x m) y := by
  unfold density pole
  fun_prop (disch := exact pow_ne_zero 2 (sub_ne_zero.mpr (hy _)))

theorem phi_increment_mono {s u t : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (ht : 0 ≤ t) :
    phi (s+t) - phi s ≤ phi (u+t) - phi u := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hd : 0 < u + t - s := by linarith
  let a := (u - s) / (u + t - s)
  let d := t / (u + t - s)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hsu) hd.le
  have hb : 0 ≤ d := div_nonneg ht.le hd.le
  have had : a + d = 1 := by unfold a d; rw [← add_div, div_eq_iff hd.ne']; ring
  have h₁ : a * s + d * (u+t) = s+t := by unfold a d; field_simp; ring
  have h₂ : d * s + a * (u+t) = u := by unfold a d; field_simp; ring
  have hcv : ConvexOn ℝ (Set.Ici 0) phi := Real.convexOn_mul_log
  have c₁ := hcv.2 (x := s) (y := u+t) hs (add_nonneg (hs.trans hsu) ht.le) ha hb had
  have c₂ := hcv.2 (x := s) (y := u+t) hs (add_nonneg (hs.trans hsu) ht.le) hb ha
    (by rw [add_comm, had])
  simp only [smul_eq_mul, h₁, h₂] at c₁ c₂
  linarith [congrArg (fun z => z * phi s) had, congrArg (fun z => z * phi (u+t)) had]

theorem phi_add_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    phi s + phi t ≤ phi (s+t) := by
  have h := phi_increment_mono le_rfl hs ht
  rw [zero_add, show phi 0 = 0 by simp [phi], sub_zero] at h
  linarith

theorem entropy_integrable (hid : PhaseIdentity) (hmax : PhaseMaximum)
    {x m : ι → ℝ} (hx : Function.Injective x) (hm : ∀ i, 0 ≤ m i)
    {s : ℝ} (hs : 0 ≤ s) : Integrable (entropy x m s) := by
  obtain ⟨u, hu, _⟩ := hmax x m hm (Real.sqrt s)
  have hi := (hid x hx u (Real.sqrt s) (Real.sqrt_nonneg _)).1
  rwa [hu, Real.sq_sqrt hs] at hi

theorem phase_le_energy (hid : PhaseIdentity) (hmax : PhaseMaximum)
    {x : ι → ℝ} (hx : Function.Injective x) (u : ι → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    phase x r u ≤ energy x (mass u) (r^2) := by
  obtain ⟨v, hv, hm⟩ := hmax x _ (mass_nonneg u) r
  calc
    phase x r u ≤ phase x r v := hm u hv.symm
    _ = energy x (mass v) (r ^ 2) := ((hid x hx v r hr).2 hm).symm
    _ = _ := by rw [hv]

theorem abs_H_le_energy (hid : PhaseIdentity) (hmax : PhaseMaximum)
    {x : ι → ℝ} (hx : Function.Injective x) (u : ι → ℂ) :
    |H x u| ≤ energy x (mass u) 0 := by
  have h₁ := phase_le_energy hid hmax hx u (r := 0) le_rfl
  have h₂ := phase_le_energy hid hmax hx (fun i => conj (u i)) (r := 0) le_rfl
  simp only [phase, mul_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0),
    H_conj, mass_conj] at h₁ h₂
  exact abs_le.mpr ⟨by linarith, h₁⟩

end WeightedHilbert
