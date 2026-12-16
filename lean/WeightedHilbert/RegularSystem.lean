import WeightedHilbert.RegularPencil
import WeightedHilbert.RegularExact

/-!
# The linear system on a regular string

Coercivity gives a unique solution. Reversing the string and conjugating
preserves both the equations and their right hand side. The finite
model comparison bounds the sum of the solution.
-/
noncomputable section
open ComplexConjugate
namespace WeightedHilbert.Regular

variable {n : ℕ} {a μ : ℝ}

def Q (n : ℕ) (a μ : ℝ) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun u i := ((μ - a * endWeight n i : ℝ) : ℂ) * u i -
    Complex.I * ∑ j, u j / ((grid n i - grid n j : ℝ) : ℂ)
  map_add' u v := by
    funext i
    simp only [Pi.add_apply,add_div,Finset.sum_add_distrib]
    ring
  map_smul' c u := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply,smul_eq_mul,mul_div_assoc,← Finset.mul_sum]
    ring

theorem Q_apply (n : ℕ) (a μ : ℝ) (u : Fin n → ℂ) (i : Fin n) :
    Q n a μ u i = ((μ - a * endWeight n i : ℝ) : ℂ) * u i -
      Complex.I * ∑ j, u j / ((grid n i - grid n j : ℝ) : ℂ) := rfl

theorem Q_value (a μ : ℝ) (u : Fin n → ℂ) :
    (∑ i, conj (u i) * Q n a μ u i).re =
      (∑ i, (μ - a * endWeight n i) * mass u i) - H (grid n) u := by
  have h (i : Fin n) : conj (u i) * Q n a μ u i =
      (((μ - a * endWeight n i) * mass u i : ℝ) : ℂ) -
        ∑ j, Complex.I * conj (u i) * u j / ((grid n i - grid n j : ℝ) : ℂ) := by
    rw [Q_apply, mul_sub, mul_left_comm, Complex.ofReal_mul, mass,
      Complex.normSq_eq_conj_mul_self]
    congr 1
    rw [← mul_assoc, mul_comm (conj _),Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_div_assoc _ _ _).symm
  simp only [h,Finset.sum_sub_distrib,Complex.sub_re,Complex.re_sum,
    Complex.ofReal_re,H,cForm]

theorem Q_lower (hn : 33 ≤ n) (hn' : n ≤ 55) (h : TestPoint a) (u : Fin n → ℂ) :
    (1/10^6) * (∑ i, mass u i) ≤ (∑ i, conj (u i) * Q n a (regularLevel n a) u i).re := by
  rw [Q_value,le_sub_iff_add_le',add_comm]
  linarith only [coercive hn hn' h u]

theorem Q_bound (hn : 33 ≤ n) (hn' : n ≤ 55) (h : TestPoint a) (u : Fin n → ℂ) :
    H (grid n) u ≤ ∑ i, (regularLevel n a - a * endWeight n i) * mass u i :=
  le_trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => mass_nonneg u i)))
    (coercive hn hn' h u)

theorem Q_injective (hn : 33 ≤ n) (hn' : n ≤ 55) (h : TestPoint a) :
    Function.Injective (Q n a (regularLevel n a)) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  by_contra hne
  have hb := Q_lower hn hn' h u
  rw [hu] at hb
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,Complex.zero_re] at hb
  exact (mul_pos (by norm_num) (mass_sum_pos hne)).not_ge hb

theorem Q_solve (hn : 33 ≤ n) (hn' : n ≤ 55) (h : TestPoint a) :
    ∃! v : Fin n → ℂ, Q n a (regularLevel n a) v = 1 := by
  have hi := Q_injective hn hn' h
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective hi 1
  exact ⟨v,hv,fun w hw => hi (hw.trans hv.symm)⟩

theorem Q_cauchy {v : Fin n → ℂ} (hv : Q n a μ v = 1) (i : Fin n) :
    cauchy (grid n) v 1 (grid n i) = ((μ - a * endWeight n i : ℝ) : ℂ) * v i := by
  have ht := congrFun hv i
  rw [Q_apply,Pi.one_apply, sub_eq_iff_eq_add] at ht
  rw [ht,cauchy,Complex.ofReal_one]
  simp only [Complex.ofReal_sub]

theorem endWeight_rev (i : Fin n) : endWeight n i.rev = endWeight n i := by
  have hi : i.val + 1 ≤ n := i.isLt
  simp only [endWeight,Fin.val_rev,Nat.cast_sub hi,Nat.cast_add,Nat.cast_one]
  rw [show (n:ℝ)-(i.val+1)+1=n-i.val by ring,sub_sub_cancel,add_comm]

theorem Q_reflect (a μ : ℝ) (v : Fin n → ℂ) (i : Fin n) :
    Q n a μ (fun j => conj (v j.rev)) i = conj (Q n a μ v i.rev) := by
  have ht : (∑ j, v j / ((grid n i.rev - grid n j : ℝ) : ℂ)) =
      ∑ j, v j.rev / ((grid n j - grid n i : ℝ) : ℂ) := by
    rw [← Equiv.sum_comp Fin.revPerm (fun j => v j / ((grid n i.rev - grid n j : ℝ) : ℂ))]
    simp only [Fin.revPerm_apply, grid_rev, sub_sub_sub_cancel_left]
  rw [Q_apply,Q_apply,endWeight_rev,ht]
  simp only [map_sub,map_mul,map_sum,map_div₀,Complex.conj_ofReal,Complex.conj_I]
  have hflip (j : Fin n) :
      conj (v j.rev) / ((grid n j - grid n i : ℝ) : ℂ) =
        -(conj (v j.rev) / ((grid n i - grid n j : ℝ) : ℂ)) := by
    rw [← neg_sub (grid n i),Complex.ofReal_neg, div_neg]
  simp only [hflip,Finset.sum_neg_distrib,neg_mul_neg]

theorem Q_symmetry (hn : 33 ≤ n) (hn' : n ≤ 55) (h : TestPoint a)
    {v : Fin n → ℂ} (hv : Q n a (regularLevel n a) v = 1) (i : Fin n) : mass v i.rev = mass v i := by
  have he : (fun j => conj (v j.rev)) = v := by
    apply Q_injective hn hn' h
    funext j
    rw [Q_reflect,hv,Pi.one_apply,Pi.one_apply,map_one]
  calc
    _ = Complex.normSq (conj (v i.rev)) := (Complex.normSq_conj _).symm
    _ = _ := congrArg Complex.normSq (congrFun he i)

theorem regular_model (hn : 33 ≤ n) (hn' : n ≤ 55) (h : TestPoint a) :
    ModelBound n a (regularLevel n a) := by
  by_cases ha : n = 42 ∨ n = 43
  · rw [regularLevel,if_pos ha]
    exact modelBound_curve (by omega) a
  intro u
  by_cases hu : u = 0
  · simp [hu]
  exact (strict_level hn hn' (not_or.mp ha).1 (not_or.mp ha).2 h u hu).le

theorem Q_budget {v : Fin n → ℂ} (hb : ModelBound n a μ) (ha : 0 < a)
    (hv : Q n a μ v = 1) : (∑ i, v i).re ≤ a * ((n:ℝ)+1) := by
  have hv' := Q_value a μ v
  rw [hv] at hv'
  simp only [Pi.one_apply,mul_one,← map_sum,Complex.conj_re,sub_mul,
    Finset.sum_sub_distrib,← Finset.mul_sum,mul_assoc] at hv'
  have hd : (∑ i, v i).re =
      μ * (∑ i, mass v i) - a * diag n v - H (grid n) v := by
    simpa only [diag, Finset.mul_sum, mul_assoc] using hv'
  have h₁ : Complex.normSq (∑ i, v i) / (a*((n:ℝ)+1)) ≤ (∑ i, v i).re := by
    rw [hd]
    have h₂ := hb v
    unfold model at h₂
    linarith only [h₂]
  have h₀ : 0 < a*((n:ℝ)+1) := by positivity
  have hh := (div_le_iff₀ h₀).mp h₁
  rw [Complex.normSq_apply] at hh
  nlinarith only [h₀, hh, sq_nonneg ((∑ i,v i).im)]

end WeightedHilbert.Regular
