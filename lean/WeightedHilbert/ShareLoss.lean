import WeightedHilbert.Minimizer

/-!
# Sharp quadratic cost of changing a proportion

Subtract the balanced average before dividing by the square. This
leaves a second difference at the balanced share and a first difference
of the two curves. Each has a limit without any assumption on the higher
derivatives of the moving minimizer.
-/
noncomputable section
open Filter Topology
namespace WeightedHilbert.Mixture

variable {t p a μ : ℝ} {m : ℕ} {data : Tab.Data.Files}

lemma decomposition (h : Crossing a μ) (hp : p ≠ share a) (ht : t ≠ a) :
    (μ-average p t)/(p-share a)^2 =
      -(((average (share a) t - μ)/(t-a)^2)*((t-a)/(p-share a))^2 +
        (slope (curve 42) a t - slope (curve 43) a t)*((t-a)/(p-share a))) := by
  rw [change_average p (share a),slope_def_field,slope_def_field,h.left,h.right]
  have hb := sub_ne_zero.mpr hp
  have hd := sub_ne_zero.mpr ht
  field_simp
  ring

theorem expansion (h : Crossing a μ) :
    Tendsto (fun p => (μ-average p (minimizer p))/(p-share a)^2)
      (𝓝[≠] (share a)) (𝓝 (coefficient a)) := by
  have hm := minimizer_limit h
  have h₁ := (average_expansion h).comp hm
  have h₂ := minimizer_rate h
  have h₃ := ((hasDerivAt_iff_tendsto_slope.mp (derivative (Or.inl rfl) h)).sub
    (hasDerivAt_iff_tendsto_slope.mp (derivative (Or.inr rfl) h))).comp hm
  have hh := ((h₁.mul (h₂.pow 2)).add (h₃.mul h₂)).neg
  have he : -(bend a/2*(-slopeGap a/bend a)^2 +
        (speed 42 a-speed 43 a)*(-slopeGap a/bend a)) = coefficient a := by
    have hb := (bend_pos h).ne'
    unfold coefficient slopeGap
    field_simp
    ring
  rw [he] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin,hm.eventually self_mem_nhdsWithin] with p hp ht
  exact (decomposition h hp ht).symm

/-- The exact coefficient for the least Hilbert constant on a slice. -/
theorem loss_of_checks (h : Crossing a μ) (hr : Regular.verify m = true)
    (ht : Tab.Data.verify data = true) :
    Tendsto (fun p => (μ-sInf (boundAt p))/(p-share a)^2)
      (𝓝[≠] (share a)) (𝓝 (coefficient a)) := by
  refine (expansion h).congr' ?_
  filter_upwards [(minimizer_near h).filter_mono nhdsWithin_le_nhds] with p hp
  rw [(hp.least hr ht).csInf_eq]

lemma local_quadratic (h : Crossing a μ) :
    ∀ᶠ p in 𝓝 (share a), Balanced p (minimizer p) ∧
      average p (minimizer p) + coefficient a/2*(p-share a)^2 ≤ μ := by
  have he := (expansion h).eventually_const_le (half_lt_self (coefficient_pos h))
  filter_upwards [minimizer_near h,eventually_nhdsWithin_iff.mp he] with p hp hl
  refine ⟨hp,?_⟩
  by_cases hq : p = share a
  · rw [hq,sub_self,zero_pow (by decide),mul_zero,add_zero]
    rw [hq] at hp
    exact hp.minimal.2 ⟨a,h.pos,average_eq h _⟩
  have hh := (le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hq))).mp (hl hq)
  linarith

end WeightedHilbert.Mixture
