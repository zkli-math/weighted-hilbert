import WeightedHilbert.SieveBasic

/-!
# Sharpness of the mean-square estimate

Moving a frequency by less than a single wavelength changes its
terminal phase arbitrarily. Perturb all the frequencies in this way,
then let the length of the interval go to infinity.
-/

noncomputable section
open Real Filter ComplexConjugate MeasureTheory
open scoped Topology
namespace WeightedHilbert.Sieve
open Dirichlet

variable {ι : Type} [Fintype ι] {x b : ι → ℝ}

def target (z : ℂ) := (conj z / z).arg

lemma target_spec (z : ℂ) : z * Complex.exp ((target z : ℂ) * Complex.I) = conj z := by
  by_cases h : z = 0
  · simp [h]
  have h₁ := Complex.norm_mul_exp_arg_mul_I (conj z / z)
  rw [norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr h),Complex.ofReal_one,
    one_mul] at h₁
  rw [target,h₁,mul_div_cancel₀ _ h]

def offset (z : ℂ) (x T : ℝ) : ℝ :=
  P * Int.fract ((target z - T * x) / P) / T

def adjust (x : ι → ℝ) (u : ι → ℂ) (T : ℝ) : ι → ℝ :=
  fun i => x i + offset (u i) (x i) T

lemma offset_range (z : ℂ) (x : ℝ) {T : ℝ} (ht : 0 < T) :
    0 ≤ offset z x T ∧ offset z x T ≤ P/T :=
  ⟨div_nonneg (mul_nonneg P_pos.le (Int.fract_nonneg _)) ht.le,
    div_le_div_of_nonneg_right (mul_le_of_le_one_right P_pos.le
      (Int.fract_lt_one _).le) ht.le⟩

omit [Fintype ι] in
theorem terminal (x : ι → ℝ) (u : ι → ℂ) {T : ℝ} (ht : 0 < T) :
    rotate (adjust x u T) u T = fun i => conj (u i) := by
  funext i
  let r := (target (u i) - T*x i) / P
  have he : T * adjust x u T i = target (u i) - (⌊r⌋:ℝ) * P := by
    change T * (x i + P * Int.fract r / T) = _
    rw [mul_add,mul_div_cancel₀ _ ht.ne',Int.fract]
    unfold r
    field_simp [P_pos.ne']
    ring
  have hh : Complex.I * (T:ℂ) * (adjust x u T i : ℂ) =
      (target (u i):ℂ)*Complex.I - (⌊r⌋:ℂ)*(2*π*Complex.I) := by
    rw [mul_assoc,← Complex.ofReal_mul,he]
    unfold P
    push_cast
    ring
  rw [rotate,hh,Complex.exp_sub,Complex.exp_int_mul_two_pi_mul_I,div_one,target_spec]

theorem shift_small : Tendsto (fun T : ℝ => P/T) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

omit [Fintype ι] in
theorem adjust_limit (x : ι → ℝ) (u : ι → ℂ) (i : ι) :
    Tendsto (fun T => adjust x u T i) atTop (𝓝 (x i)) := by
  have hs : Tendsto (offset (u i) (x i)) atTop (𝓝 0) :=
    squeeze_zero' ((eventually_gt_atTop 0).mono fun _ ht =>
      (offset_range _ _ ht).1)
      ((eventually_gt_atTop 0).mono fun _ ht => (offset_range _ _ ht).2) shift_small
  simpa only [add_zero] using hs.const_add (x i)

theorem adjusted_sep (hb : Admissible x b) (u : ι → ℂ) :
    ∀ᶠ T in atTop, Admissible (adjust x u T) (fun i => b i - P/T) := by
  have hgood : ∀ᶠ T in atTop, ∀ i, P/T < b i :=
    eventually_all.mpr fun i => shift_small.eventually_lt_const (hb.pos i)
  filter_upwards [eventually_gt_atTop 0,hgood] with T ht hT
  refine ⟨fun i => sub_pos.mpr (hT i),fun i j hij => ?_⟩
  have hi := offset_range (u i) (x i) ht
  have hj := offset_range (u j) (x j) ht
  have hh := hb.sep i j hij
  unfold adjust
  rcases le_total 0 (x i - x j) with h | h
  · rw [abs_of_nonneg h] at hh
    exact le_trans (by linarith only [hi.1,hj.2,hh]) (le_abs_self _)
  · rw [abs_of_nonpos h] at hh
    exact le_trans (by linarith only [hi.2,hj.1,hh]) (neg_le_abs _)

/-- Continuity off the diagonal, and the identically zero diagonal. -/
theorem H_limit (hx : Function.Injective x) (u : ι → ℂ) :
    Tendsto (fun T => H (adjust x u T) u) atTop (𝓝 (H x u)) := by
  unfold H
  refine Complex.continuous_re.continuousAt.tendsto.comp ?_
  unfold cForm
  refine tendsto_finset_sum _ (fun i _ => tendsto_finset_sum _ (fun j _ => ?_))
  by_cases h : i = j
  · simp [h]
  · exact tendsto_const_nhds.div
      ((adjust_limit x u i).sub (adjust_limit x u j)).ofReal
      (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hx.ne h)))

theorem W_limit (hb : Admissible x b) (u : ι → ℂ) :
    Tendsto (fun T => W (fun i => b i - P/T) u) atTop (𝓝 (W b u)) := by
  unfold W weight
  refine tendsto_finset_sum _ fun i _ => ?_
  exact tendsto_const_nhds.div
    (show Tendsto (fun T => b i - P/T) atTop (𝓝 (b i)) by
      simpa only [sub_zero] using shift_small.const_sub (b i)) (hb.pos i).ne'

theorem negative_bound {C : ℝ} (hm : MeanUpper C) (hb : Admissible x b) (u : ι → ℂ) :
    -H x u ≤ C * W b u := by
  apply le_of_tendsto_of_tendsto (H_limit hb.injective u).neg
    ((W_limit hb u).const_mul C)
  filter_upwards [eventually_gt_atTop 0,adjusted_sep hb u] with T hT hsep
  have h := hm _ _ hsep u T hT
  have he := mean_square hsep.injective u T
  rw [terminal x u hT,H_conj] at he
  unfold total at h
  change -H (adjust x u T) u ≤ C * W _ u
  linarith only [he,h]

theorem mean_iff {C : ℝ} : MeanUpper C ↔ Works C := by
  constructor
  · intro h I _ x b hb u
    have hp := negative_bound h hb.toAdmissible (fun i => conj (u i))
    rw [H_conj,neg_neg,W,mass_conj] at hp
    exact abs_le.mpr ⟨neg_le.mp (negative_bound h hb.toAdmissible u),hp⟩
  · intro h I _ x b hb u T _
    have hp := (abs_le.mp (h.mean_square hb u T)).2
    unfold total
    linarith only [hp]

end WeightedHilbert.Sieve
