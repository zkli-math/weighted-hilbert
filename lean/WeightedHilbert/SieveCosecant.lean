import WeightedHilbert.SieveCircle

/-!
# Identification with the cosecant

A rotation through half a period changes twice the boundary remainder
into the cosecant form, up to multiplication by a complex unit.
-/

noncomputable section
open Real ComplexConjugate
namespace WeightedHilbert.Sieve
open Dirichlet

variable {ι : Type} [Fintype ι] {x b : ι → ℝ}

theorem ratio_swap (x y : ℝ) : conj (ratio y x) = ratio x y := by
  rw [ratio_conj,ratio,ratio,← Complex.exp_neg]
  congr 1
  unfold frequency
  push_cast
  ring

theorem remainder_real (x : ι → ℝ) (u : ι → ℂ) :
    (remainder x u : ℂ) = ∑ i, ∑ j, conj (u i)*u j / (1-ratio (x i) (x j)) := by
  apply Complex.conj_eq_iff_re.mp
  simp only [map_sum,map_div₀,map_mul,map_sub,map_one,starRingEnd_self_apply,
    ratio_swap]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

theorem ratio_sin (x y : ℝ) :
    2 * (Real.sin (π*(x-y)):ℂ) =
      (1 - ratio x y) * (Complex.exp (frequency x y * (-π:ℝ)) * -Complex.I) := by
  let z : ℂ := ((π*(x-y):ℝ):ℂ)
  have h₁ : frequency x y * (-π:ℝ) = z * Complex.I := by
    unfold frequency z
    push_cast
    ring
  have h₂ : frequency x y * (P:ℂ) + z * Complex.I = -z * Complex.I := by
    unfold frequency z P
    push_cast
    ring
  rw [Complex.ofReal_sin,Complex.two_sin,ratio,h₁,sub_mul 1,one_mul,
    ← mul_assoc (Complex.exp _),← Complex.exp_add,h₂]
  unfold z
  ring

theorem ratio_convert (x y : ℝ) (z : ℂ) :
    2*(z / (1-ratio x y)) =
      -Complex.I * (z*Complex.exp (frequency x y * (-π:ℝ)) / (Real.sin (π*(x-y)):ℂ)) := by
  let u := Complex.exp (frequency x y * (-π:ℝ)) * -Complex.I
  have hu : u ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (neg_ne_zero.mpr Complex.I_ne_zero)
  rw [← mul_div_assoc,← mul_div_mul_right _ _ hu,← ratio_sin x y]
  rw [← mul_div_assoc]
  rw [mul_assoc (2:ℂ),mul_div_mul_left _ _ (two_ne_zero' ℂ)]
  unfold u
  ring

theorem circle_norm (x : ι → ℝ) (u : ι → ℂ) :
    ‖circleSum x (rotate x u (-π))‖ = |2 * remainder x u| := by
  have h : ((2 * remainder x u : ℝ) : ℂ) =
      -Complex.I * circleSum x (rotate x u (-π)) := by
    rw [Complex.ofReal_mul,Complex.ofReal_ofNat,remainder_real,circleSum]
    simp only [Finset.mul_sum,rotate_pair,ratio_convert]
  have he := congrArg norm h
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_mul,norm_mul,norm_neg,Complex.norm_I,
    one_mul] using he.symm

theorem upper_of_cosecant {A : ℝ} (hc : Cosecant A 0) : Upper A 0 := by
  intro I _ x b hb u n _
  have hh (v : I → ℂ) : |2 * remainder x v| ≤ A * W b v := by
    have h := hc x b hb (rotate x v (-π))
    rwa [circle_norm,zero_mul,add_zero,weight_rotate] at h
  have h1 := (abs_le.mp (hh u)).2
  have h2 := (abs_le.mp (hh (rotate x u (P*n)))).1
  rw [weight_rotate] at h2
  rw [sub_zero]
  linarith only [sample_error hb u n,h1,h2]

end WeightedHilbert.Sieve
