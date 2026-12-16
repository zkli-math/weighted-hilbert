import WeightedHilbert.CircleBest
import WeightedHilbert.Rate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The finite comparison with q squared copies
-/
noncomputable section
open Finset Real ComplexConjugate Filter
open scoped Classical Topology
namespace WeightedHilbert.Sieve.Fixed
open Dirichlet Rate
variable {r m N : ℕ} {A τ : ℝ} {x b : Fin r → ℝ}

variable {q : ℕ}

lemma finite_cap (hr : 2 ≤ r) : finiteConstant r ≤ 3.19 := by
  obtain ⟨x,b,u,hx,hb,hu,he⟩ := (FixedSize.maximum hr).1
  rw [← he,norm_hilbertSum,div_le_iff₀ (W_pos hb.toAdmissible hu)]
  exact upper_319 x b hb u

lemma error_bound (hr : 2 ≤ r) (ht : τ ∈ Set.Icc (0:ℝ) 1) (hq : r ≤ q) :
    best r τ ≤ finiteConstant (q^3)/π + 8/q := by
  have hv : 0 < q := by omega
  have hs : (1:ℝ) ≤ q := by exact_mod_cast hv
  have hp : (0:ℝ) < q := by positivity
  have hw : 2 ≤ q^2*r := hr.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hle : q^2*r ≤ q^3 := by
    rw [pow_succ q 2]
    exact Nat.mul_le_mul_left _ hq
  have he := (best_bounds hr ht).2 (q^2) (by positivity)
  apply he.trans
  rw [comparison,Nat.cast_pow,Real.sqrt_sq hp.le,add_mul,add_mul,one_div π,inv_mul_eq_div]
  have hb := div_le_div_of_nonneg_right (finite_mono hw hle) pi_pos.le
  have hx := finite_cap hw
  have hq' : 1/(q:ℝ)^2 ≤ 1/q :=
    one_div_le_one_div_of_le hp (by nlinarith)
  have hx₁ := mul_le_mul_of_nonneg_left hx (show 0 ≤ 1/(q:ℝ)^2 by positivity)
  have hx₂ := mul_le_mul_of_nonneg_left hx (show 0 ≤ 1/(q:ℝ) by positivity)
  rw [show (8:ℝ)/q = 8*(1/q) by ring]
  linarith only [hx₁,hx₂,hb,hq',one_div_pos.mpr hp]

lemma growth (c : ℝ) (hc : 0 < c) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ q : ℕ, K ≤ q → 8/(q:ℝ) ≤ c/(log q)^4 := by
  have hl : Tendsto (fun t : ℝ => (log t)^4 / t) atTop (𝓝 0) := by
    simpa [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((4:ℕ):ℝ) (show (0:ℝ)<1 from one_pos)).tendsto_div_nhds_zero
  have he := (hl.comp tendsto_natCast_atTop_atTop).eventually_le_const
    (show 0 < c/8 by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.1 (he.and (eventually_ge_atTop 2))
  refine ⟨K,(hK K le_rfl).2,fun q hq => ?_⟩
  obtain ⟨h,hq'⟩ := hK q hq
  have hp : (1:ℝ) < q := by exact_mod_cast hq'
  have h₁ := Real.log_pos hp
  have h₂ : (0:ℝ) < q := by linarith
  change (log q)^4 / q ≤ c/8 at h
  rw [div_le_div_iff₀ h₂ (by positivity)] at h ⊢
  linarith only [h]

end WeightedHilbert.Sieve.Fixed
