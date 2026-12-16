import WeightedHilbert.SawtoothCoefficient

/-! The sawtooth identity and Hilbert's bound on arithmetic progressions. -/
noncomputable section
open Real MeasureTheory Set
namespace WeightedHilbert
open Dirichlet Sawtooth

variable {n : ℕ}

/-- The unit progression has sites j+1, for j from 0 to n−1. -/
theorem sawtooth (u : Fin n → ℂ) :
    H (grid n) u = 1/(2*π) * ∫ θ in (0:ℝ)..2*π,
      (θ-π) * ‖∑ j, u j * Complex.exp (Complex.I * θ * grid n j)‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq]
  change H (grid n) u = 1/(2*π) * ∫ θ in (0:ℝ)..2*π, (θ-π) * energyAt (grid n) u θ
  rw [saw_integral, ← mul_assoc, one_div, inv_mul_cancel₀ (by positivity), one_mul]

theorem unit_progression_bound (u : Fin n → ℂ) :
    |H (grid n) u| ≤ π * ∑ i, mass u i := by
  have ht : 0 < 2*π := by positivity
  have hc : Continuous (energyAt (grid n) u) := by unfold energyAt rotate; fun_prop
  have h₁ : IntervalIntegrable (fun t => |(t-π)*energyAt (grid n) u t|) volume 0 (2*π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h₂ : IntervalIntegrable (fun t => π*energyAt (grid n) u t) volume 0 (2*π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h₃ : ∀ t ∈ Icc (0:ℝ) (2*π),
      |(t-π)*energyAt (grid n) u t| ≤ π*energyAt (grid n) u t := by
    intro t ht'
    have h₀ : 0 ≤ energyAt (grid n) u t := Complex.normSq_nonneg _
    rw [abs_mul,abs_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [ht'.1],by linarith [ht'.2]⟩) h₀
  have h := (intervalIntegral.abs_integral_le_integral_abs ht.le).trans
    (intervalIntegral.integral_mono_on ht.le h₁ h₂ h₃)
  rw [saw_integral,abs_mul,abs_of_pos ht,intervalIntegral.integral_const_mul,
    orthogonality, mul_left_comm π] at h
  exact le_of_mul_le_mul_left h ht

/-- The same inequality on any translate or dilation of the progression,
with weight equal to the inverse absolute difference between neighbors. -/
theorem arithmetic_progression_bound (a d : ℝ) (hd : d ≠ 0) (u : Fin n → ℂ) :
    |H (fun i => a+d*grid n i) u| ≤ π * W (fun _ => |d|) u := by
  have he : H (fun i => a+d*grid n i) u = H (grid n) u / d := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_div, cForm_real, cForm_real]
    simp only [cForm,add_sub_add_left_eq_sub,← mul_sub,Complex.ofReal_mul,Finset.sum_div,
      div_div,mul_comm (d:ℂ)]
  rw [he,abs_div,W,weight,← Finset.sum_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (unit_progression_bound u) (abs_pos.mpr hd).le

theorem arithmetic_progression_nearest (a d : ℝ) (hd : d ≠ 0) (hn : 2 ≤ n) :
    Nearest (fun i => a+d*grid n i) (fun _ => |d|) := by
  have h := grid_nearest hn
  refine ⟨⟨fun _ => abs_pos.mpr hd,fun i j hij => ?_⟩,fun i => ?_⟩
  · rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) (h.sep i j hij)
  · obtain ⟨j,hij,he⟩ := h.attains i
    refine ⟨j,hij,?_⟩
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, he, mul_one]

end WeightedHilbert
