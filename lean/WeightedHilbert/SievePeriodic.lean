import WeightedHilbert.SieveCosecant

/-!
# Sharp periodic forms

A change in each frequency of size at most 1/m sets the phase of the
last sample. Pass to the limit with an admissible shrinking of the
circular spacings. No partial fraction expansion is required.
-/

noncomputable section
open Real ComplexConjugate Filter
open scoped Topology
namespace WeightedHilbert.Sieve
open Dirichlet

variable {ι : Type} [Fintype ι] {x b : ι → ℝ} {A τ : ℝ}

omit [Fintype ι] in
theorem Circular.admissible (hb : Circular x b) : Admissible x b :=
  ⟨hb.pos, fun i j hij => by simpa using hb.sep i j hij 0⟩

theorem adjusted_circular (hb : Circular x b) (u : ι → ℂ) :
    ∀ᶠ T in atTop, Circular (adjust x u T) (fun i => b i - P/T) := by
  filter_upwards [eventually_gt_atTop 0, adjusted_sep hb.admissible u] with T ht h
  refine ⟨h.pos,fun i => (sub_le_self _ (div_pos P_pos ht).le).trans (hb.unit i),
    fun i j hij k => ?_⟩
  have hi := offset_range (u i) (x i) ht
  have hj := offset_range (u j) (x j) ht
  have hh := hb.sep i j hij k
  unfold adjust
  rcases le_total 0 (x i - x j + k) with h' | h'
  · rw [abs_of_nonneg h'] at hh
    exact le_trans (by linarith only [hi.1,hj.2,hh]) (le_abs_self _)
  · rw [abs_of_nonpos h'] at hh
    exact le_trans (by linarith only [hi.2,hj.1,hh]) (neg_le_abs _)

theorem remainder_limit (hb : Circular x b) (u : ι → ℂ) :
    Tendsto (fun T => remainder (adjust x u T) u) atTop (𝓝 (remainder x u)) := by
  unfold remainder
  refine Complex.continuous_re.continuousAt.tendsto.comp ?_
  refine tendsto_finset_sum _ (fun i _ => tendsto_finset_sum _ (fun j _ => ?_))
  by_cases hij : i = j
  · simp [hij]
  · have h₁ := adjust_limit x u i
    have h₂ := adjust_limit x u j
    have hh := ((h₁.sub h₂).ofReal.const_mul (-Complex.I)).mul_const (P:ℂ)
    have ht := (Complex.continuous_exp.tendsto _).comp hh
    exact tendsto_const_nhds.div (ht.const_sub 1) (sub_ne_zero.mpr (ratio_ne hb hij).symm)

theorem boundary_bound (h : Both A) (hb : Circular x b) (u : ι → ℂ) :
    |2*remainder x u| + total u ≤ A * W b u := by
  have hT : Tendsto (fun n : ℕ => P*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop P_pos
  apply le_of_tendsto_of_tendsto
    ((((remainder_limit hb u).const_mul 2).abs.add_const (total u)).comp hT)
    (((W_limit hb.admissible u).const_mul A).comp hT)
  filter_upwards [hT.eventually (eventually_gt_atTop 0),
    hT.eventually (adjusted_circular hb u)] with n hn ha
  have hs := h _ _ ha u (n+1) (Nat.succ_pos n)
  rw [reflected_error ha u n (terminal x u hn)] at hs
  exact hs

theorem cosecant_of_both (h : Both A) : Cosecant A 1 := by
  intro I _ x b hb u
  have hs := boundary_bound h hb (rotate x u π)
  have hz : rotate x (rotate x u π) (-π) = u := by
    rw [rotate_rotate,add_neg_cancel]
    funext i
    simp [rotate]
  rwa [← circle_norm,hz,total_rotate,weight_rotate,← one_mul (total u)] at hs

theorem Cosecant.weaken (h : Cosecant A τ) {σ : ℝ} (hσ : σ ≤ τ) :
    Cosecant A σ := by
  intro I _ x b hb u
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hσ (total_nonneg u))).trans
    (h x b hb u)

theorem periodic_iff (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    Cosecant A τ ↔ Works (π*A) := by
  refine ⟨fun h => Upper.works (upper_of_cosecant (Cosecant.weaken h hτ.1)),fun h => ?_⟩
  exact Cosecant.weaken (cosecant_of_both (both_iff.mpr h)) hτ.2

theorem periodic_least (h : Works answer) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    IsLeast {A : ℝ | Cosecant A τ} (answer/π) := by
  refine ⟨(periodic_iff hτ).mpr ?_,fun A ha => ?_⟩
  · rwa [mul_div_cancel₀ _ pi_pos.ne']
  · rw [div_le_iff₀ pi_pos,mul_comm A]
    exact lower_bound ((periodic_iff hτ).mp ha)


/-- The original formulation with exact local spacings and no diagonal term. -/
def Periodic (A : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (x b : I → ℝ), NearestMod x b →
    ∀ u : I → ℂ, ‖circleSum x u‖ ≤ A * W b u

theorem periodic_nearest (ha : 0 < A) : Periodic A ↔ Works (π*A) := by
  constructor
  · intro h
    apply (periodic_iff (τ := 0) ⟨le_rfl, zero_le_one⟩).mp
    intro I _ x b hb u
    rw [zero_mul,add_zero]
    rcases subsingleton_or_nontrivial I with hi | hi
    · have hz : circleSum x u = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        simp [Subsingleton.elim j i]
      rw [hz,norm_zero]
      exact mul_nonneg ha.le (W_nonneg hb.admissible _)
    obtain ⟨d,hd,hle⟩ := nearest_exists hb
    exact (h x d hd u).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ =>
        div_le_div_of_nonneg_left (mass_nonneg u i) (hb.pos i) (hle i)) ha.le)
  · intro h I _ x b hb u
    simpa only [zero_mul,add_zero] using
      (periodic_iff (τ := 0) ⟨le_rfl, zero_le_one⟩).mpr h x b hb.toCircular u

theorem periodic_original_least (h : Works answer) :
    IsLeast {A : ℝ | 0 < A ∧ Periodic A} (answer/π) := by
  refine ⟨⟨coefficient_pos,(periodic_nearest coefficient_pos).mpr ?_⟩,?_⟩
  · rwa [mul_div_cancel₀ _ pi_pos.ne']
  · rintro A ⟨ha,hp⟩
    rw [div_le_iff₀ pi_pos,mul_comm A]
    exact lower_bound ((periodic_nearest ha).mp hp)

theorem cosecant (h : Works answer) (hb : Circular x b) (u : ι → ℂ) :
    ‖∑ i, ∑ j, conj (u i) * u j / (Real.sin (π*(x i-x j)):ℂ)‖ +
      ∑ i, ‖u i‖^2 ≤ answer/π * ∑ i, ‖u i‖^2 / b i := by
  simpa only [circleSum,one_mul,total,W,weight,mass,Complex.normSq_eq_norm_sq] using
    (periodic_least h (τ := 1) ⟨zero_le_one,le_rfl⟩).1 x b hb u

end WeightedHilbert.Sieve

