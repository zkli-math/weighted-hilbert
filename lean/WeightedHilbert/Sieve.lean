import WeightedHilbert.SieveDuality
import WeightedHilbert.LowerBound
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The optimal coefficient in the weighted large sieve

The equivalence of inequalities does not use either large computation.
The numerical value follows by specializing to the sharp Hilbert bound.
-/

noncomputable section
open Real
namespace WeightedHilbert.Sieve

theorem coefficient_digits :
    (1005258700719564288:ℝ)/10^18 < answer/π ∧
      answer/π < 1005258700719564289/10^18 := by
  obtain ⟨h₁,h₂⟩ := answer_decimal
  rw [lt_div_iff₀ pi_pos,div_lt_iff₀ pi_pos]
  constructor <;> linarith only [h₁,h₂,pi_gt_d20,pi_lt_d20]

theorem coefficient_pos : 0 < answer / π :=
  (show (0:ℝ) < 1005258700719564288/10^18 by norm_num).trans coefficient_digits.1

theorem least (h : Works answer) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    IsLeast {A : ℝ | 0 < A ∧ Primal A τ} (answer/π) := by
  refine ⟨⟨coefficient_pos,(primal_iff coefficient_pos hτ.2 hτ.1).mpr ?_⟩,?_⟩
  · rwa [mul_div_cancel₀ _ pi_pos.ne']
  · rintro A ⟨ha,hp⟩
    rw [div_le_iff₀ pi_pos,mul_comm A]
    exact lower_bound ((primal_iff ha hτ.2 hτ.1).mp hp)

theorem sampling_least (h : Works answer) :
    IsLeast {A : ℝ | Both A} (answer/π) := by
  refine ⟨both h,fun A ha => ?_⟩
  rw [div_le_iff₀ pi_pos,mul_comm A]
  exact lower_bound (both_iff.mp ha)

theorem mean_least (h : Works answer) :
    IsLeast {C : ℝ | MeanUpper C} answer :=
  ⟨mean_iff.mpr h,fun _ hc => lower_bound (mean_iff.mp hc)⟩

theorem large_sieve (h : Works answer) {ι : Type} [Fintype ι] {x b : ι → ℝ}
    (hb : NearestMod x b) {N : ℕ} (hn : 0 < N) (a : Fin N → ℂ) :
    (∑ i, ‖∑ k : Fin N,
        a k * Complex.exp (Complex.I * ((2*π*k.val:ℝ):ℂ) * (x i:ℂ))‖^2 /
          ((N:ℝ)-1+(answer/π)/b i)) ≤ ∑ k, ‖a k‖^2 := by
  have he := (least h (τ := 1) ⟨zero_le_one,le_rfl⟩).1.2 x b hb N hn a
  simpa only [W,weight,D,mass,fourier,total,P,Complex.normSq_eq_norm_sq] using he

end WeightedHilbert.Sieve
