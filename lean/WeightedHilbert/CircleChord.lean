import WeightedHilbert.CircleSquares

/-!
# Chords and the point at infinity

Select the cut at half a nearest spacing from one site. Then every
site is at least half its own spacing from the cut. This suffices
for all copies at once.
-/
noncomputable section
open Finset Real ComplexConjugate
open scoped Classical
namespace WeightedHilbert.Sieve.Lift
open Dirichlet
variable {ι : Type} [Fintype ι] {x b : ι → ℝ} {m n : ℕ} {a τ A : ℝ}

lemma sine_estimate {t : ℝ} (ht : 0 < t) (ht' : t ≤ π/2) :
    0 < sin t ∧ 1/sin t ≤ 1/t+1 := by
  have h₂ : t/2 ≤ sin t := by
    refine le_trans ?_ (Real.mul_le_sin ht.le ht')
    have he : 1/2 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four]
    linarith only [mul_le_mul_of_nonneg_right he ht.le]
  have h : 0 < sin t := by linarith only [ht,h₂]
  refine ⟨h,?_⟩
  field_simp
  rcases le_total t 1 with hl|hl
  · have h₃ := Real.sin_gt_sub_cube ht hl
    linarith only [h₃,mul_le_mul_of_nonneg_right hl (sq_nonneg t),
      mul_le_mul_of_nonneg_left h₂ ht.le,sq_nonneg t]
  · linarith only [mul_le_mul_of_nonneg_right hl h.le,h₂]

lemma chord_abs (d : ℝ) : ‖1-unit d‖ = 2 * |sin (π * d)| := by
  have he := congrArg norm (ratio_sin 0 d)
  have h : ‖Complex.exp (frequency 0 d * (-π:ℝ))‖ = 1 := by
    simp [Complex.norm_exp,frequency]
  rw [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    norm_mul,norm_mul,h,norm_neg,Complex.norm_I,one_mul,mul_one,
    ratio_unit,unit_zero,div_one,zero_sub,mul_neg,sin_neg,abs_neg] at he
  exact he.symm

lemma chord_round (x : ℝ) : ‖1-unit x‖ = 2 * sin (π * |x - round x|) := by
  let y : ℝ := x - round x
  have h : unit y = unit x := by rw [show y=x-round x from rfl,unit_sub,unit_int,div_one]
  have hy : π * |y| ≤ π / 2 := by
    have hs : |y| ≤ 1/2 := abs_sub_round x
    linarith only [mul_le_mul_of_nonneg_left hs pi_pos.le]
  have ht : 0 ≤ sin (π*|y|) := (by
    have h' := Real.mul_le_sin (by positivity : 0 ≤ π * |y|) hy
    exact (show 0 ≤ 2/π*(π*|y|) by positivity).trans h')
  change ‖1-unit x‖ = 2 * sin (π * |y|)
  rw [← h,chord_abs]
  congr 1
  rcases le_total 0 y with he|he
  · rw [abs_of_nonneg he] at ht ⊢; exact abs_of_nonneg ht
  · rw [abs_of_nonpos he,mul_neg,Real.sin_neg] at ht ⊢
    exact abs_of_nonpos (by linarith)

lemma chord_bound {x d : ℝ} (hd : 0 < d) (h : ∀ k : ℤ, d ≤ |x+k|) :
    4*d ≤ ‖1-unit x‖ ∧ 2/‖1-unit x‖ ≤ 1/(π*d) + 1 := by
  have hh : d ≤ |x-round x| := by simpa [sub_eq_add_neg] using h (-round x)
  have hl := lt_of_lt_of_le hd hh
  have ht := mul_pos pi_pos hl
  have hy : π * |x-round x| ≤ π / 2 := by
    linarith only [mul_le_mul_of_nonneg_left (abs_sub_round x) pi_pos.le]
  rw [chord_round]
  constructor
  · have he := Real.mul_le_sin ht.le hy
    rw [← mul_assoc,div_mul_cancel₀ _ Real.pi_ne_zero] at he
    linarith only [hh,he]
  rw [show 2 / (2 * sin (π * |x - round x|)) = 1 / sin (π * |x - round x|) by ring]
  have hs := (sine_estimate ht hy).2
  have hw := one_div_le_one_div_of_le (mul_pos pi_pos hd)
    (mul_le_mul_of_nonneg_left hh pi_pos.le)
  linarith only [hw,hs]

lemma chord_pair (x y : ℝ) : ‖unit x-unit y‖ = ‖1-unit (y-x)‖ := by
  have h : unit x - unit y = unit x * (1-unit (y-x)) := by
    rw [unit_sub,mul_sub,mul_one,mul_div_cancel₀ _ (unit_ne x)]
  rw [h,norm_mul,norm_unit,one_mul]

omit [Fintype ι] in
lemma cut (h : Circular x b) (i : ι) (j : ι) (k : ℤ) :
    b j/2 ≤ |(x j-(x i+b i/2))+k| := by
  by_cases hij : j = i
  · subst j
    rcases le_total k 0 with hk|hk
    · have hk' : (k:ℝ) ≤ 0 := by exact_mod_cast hk
      exact le_trans (by linarith only [hk']) (neg_le_abs _)
    by_cases he : k = 0
    · subst k; rw [Int.cast_zero]; exact le_trans (by linarith) (neg_le_abs _)
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    exact le_trans (by linarith only [hk',h.unit i]) (le_abs_self _)
  have h₁ := h.sep j i hij k
  have h₂ := h.sep i j (Ne.symm hij) (-k)
  rw [Int.cast_neg,show x i-x j+ -(k:ℝ) = -(x j-x i+k) by ring,abs_neg] at h₂
  have h₃ := abs_add_le (x j-(x i+b i/2)+(k:ℝ)) (b i/2)
  rw [show x j-(x i+b i/2)+(k:ℝ)+b i/2 = x j-x i+k by ring,
    abs_of_nonneg (by linarith [h.pos i] : 0 ≤ b i/2)] at h₃
  linarith only [h₁,h₂,h₃]

lemma cut_sum {d y : ℝ} (hd : 0 < d) (hc : 2*d ≤ ‖1-unit y‖) (hm : 0 < m) :
    (∑ l : Fin m, 2/‖1-root y l‖) ≤ m * √(m:ℝ)/d := by
  have hy : unit y ≠ 1 := by
    intro he
    rw [he,sub_self,norm_zero] at hc
    linarith
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hx : 0 < ‖1-unit y‖ := lt_of_lt_of_le (by positivity) hc
  have h₂ := pow_le_pow_left₀ (show (0:ℝ) ≤ 2*d by positivity) hc 2
  have hs : (∑ l : Fin m, (2/‖1-root y l‖)^2) ≤ ((m:ℝ)/d)^2 := by
    rw [root_sq_sum hy,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (m:ℝ))]
  let t := √(m:ℝ)/d
  have ht : 0 < t := by unfold t; positivity
  have ht' : (m:ℝ) * t^2 = ((m:ℝ)/d)^2 := by
    rw [show t=√(m:ℝ)/d from rfl,div_pow,div_pow,Real.sq_sqrt hp.le,mul_div_assoc',sq]; ring
  have hv (l : Fin m) : 2*t*(2/‖1-root y l‖) ≤ t^2+(2/‖1-root y l‖)^2 := by
    linarith only [sq_nonneg (t-2/‖1-root y l‖)]
  have ha := sum_le_sum (s := univ) (fun l _ => hv l)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at ha
  rw [mul_div_assoc]
  change _ ≤ m*t
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith only [ha,hs,ht']

end WeightedHilbert.Sieve.Lift
