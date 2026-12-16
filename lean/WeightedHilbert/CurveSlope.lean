import WeightedHilbert.FixedShare

/-!
# Differentiating the normalized solution

Only one inverse is needed. Multiply the difference quotient by the
fixed invertible map at the crossing. The result is a continuous
vector times a difference quotient whose limit we already know.
-/
noncomputable section
open Filter Topology
namespace WeightedHilbert.Mixture
open Regular

variable {n : ℕ} {t a : ℝ}

lemma vector_quotient (hn : n = 42 ∨ n = 43) (ha : TestPoint a) (ht : TestPoint t)
    (he : t ≠ a) (i : Fin n) :
    Q n a (curve n a) (slope (vector n) a t) i =
    ((endWeight n i - slope (curve n) a t : ℝ) : ℂ) * vector n t i := by
  rw [slope_def_module,LinearMap.map_smul_of_tower,map_sub,solves hn ha,
    ← solves hn ht,Pi.smul_apply,Pi.sub_apply,Q_apply,Q_apply,Complex.real_smul,
    slope_def_field]
  push_cast
  have hh : (t:ℂ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
  field_simp
  ring

theorem vector_differentiable (hn : n = 42 ∨ n = 43) (ha : TestPoint a) :
    DifferentiableAt ℝ (vector n) a := by
  have hi := Q_injective (by omega : 33 ≤ n) (by omega) ha
  rw [regularLevel,if_pos hn] at hi
  let E := (LinearEquiv.ofBijective (Q n a (curve n a))
    ⟨hi,LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv
  let w : Fin n → ℂ := fun i => ((endWeight n i-speed n a : ℝ) : ℂ) * vector n a i
  have hh : Tendsto (fun t => E (slope (vector n) a t)) (𝓝[≠] a) (𝓝 w) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have h₁ : Tendsto (fun t => endWeight n i - slope (curve n) a t) (𝓝[≠] a)
        (𝓝 (endWeight n i-speed n a)) :=
      tendsto_const_nhds.sub (hasDerivAt_iff_tendsto_slope.mp (derivative_at hn ha))
    have h₂ : Tendsto (fun t => vector n t i) (𝓝[≠] a) (𝓝 (vector n a i)) :=
      (continuousAt_pi.mp (vector_continuous hn ha) i).tendsto.mono_left nhdsWithin_le_nhds
    refine (((Complex.continuous_ofReal.tendsto _).comp h₁).mul h₂).congr' ?_
    filter_upwards [ha.near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hne
    exact (vector_quotient hn ha ht hne i).symm
  have hd : HasDerivAt (vector n) (E.symm w) a := by
    rw [hasDerivAt_iff_tendsto_slope]
    simpa only [Function.comp_def,E.symm_apply_apply] using (E.symm.continuous.tendsto w).comp hh
  exact hd.differentiableAt

theorem speed_differentiable (hn : n = 42 ∨ n = 43) (ha : TestPoint a) :
    DifferentiableAt ℝ (speed n) a := by
  have h (i : Fin n) : DifferentiableAt ℝ (fun t => mass (vector n t) i) a := by
    have hv := differentiableAt_pi.mp (vector_differentiable hn ha) i
    have hr := Complex.reCLM.differentiableAt.comp a hv
    have hi := Complex.imCLM.differentiableAt.comp a hv
    simp only [mass,Complex.normSq_apply]
    exact (hr.mul hr).add (hi.mul hi)
  have h₁ : DifferentiableAt ℝ (fun t => diag n (vector n t)) a :=
    DifferentiableAt.fun_sum fun i _ => (differentiableAt_const (endWeight n i)).mul (h i)
  have h₂ : DifferentiableAt ℝ (total n) a := DifferentiableAt.fun_sum fun i _ => h i
  exact (h₁.sub (differentiableAt_const ((n:ℝ)+1))).div h₂ (total_pos hn ha).ne'

end WeightedHilbert.Mixture
