import WeightedHilbert.CircleUpper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Shrinking a real configuration into an arc
-/
noncomputable section
open Finset Real ComplexConjugate Filter
open scoped Classical Topology
namespace WeightedHilbert.Sieve.Fixed
open Dirichlet Rate
variable {r m N : ℕ} {A τ : ℝ} {x b : Fin r → ℝ}

lemma circular_small (hb : Admissible x b) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Circular (fun i => h*x i) (fun i => h*b i) := by
  have hl : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hall : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, h*b i < 1/2 ∧ h*|x i| < 1/4 := by
    apply eventually_all.mpr
    intro i
    exact ((hl.mul_const (b i)).eventually_lt_const (by norm_num)).and
      ((hl.mul_const |x i|).eventually_lt_const (by norm_num))
  filter_upwards [self_mem_nhdsWithin,hall] with h hh he
  change 0 < h at hh
  have hs (i : Fin r) : |h*x i| < 1/4 := by rw [abs_mul,abs_of_pos hh]; exact (he i).2
  refine ⟨fun i => mul_pos hh (hb.pos i),fun i => (he i).1.le.trans (by norm_num),?_⟩
  intro i j hij k
  by_cases hk : k = 0
  · rw [hk,Int.cast_zero,add_zero,← mul_sub,abs_mul,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left (hb.sep i j hij) hh.le
  have hk' : 1 ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hsum : |(k:ℝ)| ≤ |h*x i-h*x j+k| + |h*x i-h*x j| := by
    simpa only [add_sub_cancel_left] using abs_sub (h*x i-h*x j+k) (h*x i-h*x j)
  linarith only [hsum,hk',(he i).1,abs_sub (h*x i) (h*x j),hs i,hs j]

private lemma sinc_identity {h : ℝ} (hh : 0 < h) (s t : ℝ) :
    (s-t)*sinc (π*h*(s-t)) = sin (π*(h*s-h*t))/(π*h) := by
  rw [← mul_sub,← mul_assoc]
  by_cases e : s = t
  · simp [e]
  rw [sinc_of_ne_zero (mul_ne_zero (mul_ne_zero pi_ne_zero hh.ne') (sub_ne_zero.mpr e))]
  field_simp [sub_ne_zero.mpr e]

lemma shrink_limit (hb : Admissible x b) (u : Fin r → ℂ) :
    Tendsto (fun h : ℝ => (π*h:ℝ) * circleSum (fun i => h*x i) u)
      (𝓝[>] 0) (𝓝 (hilbertSum x u)) := by
  simp only [circleSum,hilbertSum,mul_sum]
  refine tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  have hd := sub_ne_zero.mpr (hb.injective.ne hij)
  have hl : Tendsto (fun h : ℝ => (x i-x j)*sinc (π*h*(x i-x j))) (𝓝[>] 0)
      (𝓝 (x i-x j)) := by
    have hc : Continuous (fun h : ℝ => (x i-x j)*sinc (π*h*(x i-x j))) :=
      continuous_const.mul (continuous_sinc.comp (by fun_prop))
    simpa using (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  refine (tendsto_const_nhds (x := conj (u i)*u j) |>.div hl.ofReal
    (Complex.ofReal_ne_zero.mpr hd)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  dsimp
  rw [sinc_identity hh,Complex.ofReal_div,div_div_eq_mul_div,mul_comm _ (↑(π*h):ℂ),mul_div_assoc]

end WeightedHilbert.Sieve.Fixed
