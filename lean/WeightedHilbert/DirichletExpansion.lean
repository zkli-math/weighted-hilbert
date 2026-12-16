import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import WeightedHilbert.Scaling

/-! The sign convention in the mean-square identity of Section 1. -/
noncomputable section
open ComplexConjugate MeasureTheory
namespace WeightedHilbert.Dirichlet

variable {ι : Type} [Fintype ι] {x b : ι → ℝ} {u : ι → ℂ}

def rotate (x : ι → ℝ) (u : ι → ℂ) (t : ℝ) (j : ι) : ℂ :=
  u j * Complex.exp (Complex.I * t * x j)

def energyAt (x : ι → ℝ) (u : ι → ℂ) (t : ℝ) : ℝ :=
  Complex.normSq (∑ j, rotate x u t j)

/-- The coefficient of time in the phase of the ordered pair (i,j). -/
def frequency (x y : ℝ) : ℂ := -Complex.I * ((x-y:ℝ):ℂ)

omit [Fintype ι] in
lemma rotate_mass (x : ι → ℝ) (u : ι → ℂ) (t : ℝ) :
    mass (rotate x u t) = mass u := by
  funext i
  simp [mass,rotate,Complex.normSq_eq_norm_sq,Complex.norm_exp]

omit [Fintype ι] in
lemma rotate_pair (x : ι → ℝ) (u : ι → ℂ) (t : ℝ) (i j : ι) :
    conj (rotate x u t i) * rotate x u t j =
      conj (u i) * u j * Complex.exp (frequency (x i) (x j) * t) := by
  simp only [rotate, map_mul, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  unfold frequency
  push_cast
  ring

lemma expansion (x : ι → ℝ) (u : ι → ℂ) (t : ℝ) (w : ℝ → ℝ) :
    ((w t * energyAt x u t : ℝ):ℂ) =
      ∑ i, ∑ j, conj (u i) * u j * (w t * Complex.exp (frequency (x i) (x j) * t)) := by
  rw [Complex.ofReal_mul, energyAt, Complex.normSq_eq_conj_mul_self, map_sum,
    Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [rotate_pair]
  ring

lemma integral_expansion (x : ι → ℝ) (u : ι → ℂ) (T : ℝ) {w : ℝ → ℝ}
    (hw : Continuous w) :
    (↑(∫ t in (0:ℝ)..T, w t * energyAt x u t):ℂ) =
      ∑ i, ∑ j, conj (u i) * u j *
        ∫ t in (0:ℝ)..T, (w t:ℂ) * Complex.exp (frequency (x i) (x j) * t) := by
  rw [← intervalIntegral.integral_ofReal]
  simp only [expansion]
  rw [intervalIntegral.integral_finset_sum
    (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finset_sum
    (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul]

lemma frequency_ne_zero {a b : ℝ} (h : a ≠ b) : frequency a b ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h))

lemma div_frequency {a b : ℝ} (h : a ≠ b) (z : ℂ) :
    z / frequency a b = Complex.I * z / ((a-b:ℝ):ℂ) := by
  rw [div_eq_div_iff (frequency_ne_zero h)
    (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h)), frequency]
  calc
    _ = -(Complex.I*Complex.I) * z * ((a-b:ℝ):ℂ) := by rw [Complex.I_mul_I]; ring
    _ = _ := by ring

omit [Fintype ι] in
lemma pair_integral [DecidableEq ι] (hx : Function.Injective x)
    (u : ι → ℂ) (T : ℝ) (i j : ι) :
    (conj (u i) * u j) * (∫ t in (0:ℝ)..T, Complex.exp (frequency (x i) (x j) * t)) =
      (if j = i then (T:ℂ) * (mass u i:ℂ) else 0) +
      (Complex.I * conj (rotate x u T i) * rotate x u T j / ((x i-x j:ℝ):ℂ) -
       Complex.I * conj (u i) * u j / ((x i-x j:ℝ):ℂ)) := by
  by_cases h : j = i
  · subst j
    simp [frequency, mass, Complex.normSq_eq_conj_mul_self, intervalIntegral.integral_const,
      Complex.real_smul]
    all_goals ring
  have h' := hx.ne (Ne.symm h)
  rw [if_neg h,zero_add,integral_exp_mul_complex (frequency_ne_zero h'),
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_frequency h',
    mul_assoc Complex.I (conj _), rotate_pair]
  ring

theorem mean_square (hx : Function.Injective x) (u : ι → ℂ) (T : ℝ) :
    (∫ t in (0:ℝ)..T, energyAt x u t) - T * ∑ i, mass u i =
      H x (rotate x u T) - H x u := by
  classical
  have h := integral_expansion x u T (w := fun _ => 1) continuous_const
  simp only [one_mul,Complex.ofReal_one, pair_integral hx, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,Complex.ofReal_sub,cForm_real,cForm_real,
    Complex.ofReal_mul,Complex.ofReal_sum,sub_eq_iff_eq_add,add_comm]
  exact h

end WeightedHilbert.Dirichlet
