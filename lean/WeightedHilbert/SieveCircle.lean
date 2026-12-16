import WeightedHilbert.Sieve

/-!
# The periodic Hilbert form

Expanding the square in a finite sample gives a difference of two
boundary terms. Choosing the last sampled phases to be the conjugates
of the first ones makes the two terms add in absolute value.
-/

noncomputable section
open Real ComplexConjugate
namespace WeightedHilbert.Sieve
open Dirichlet

variable {ι : Type} [Fintype ι] {x b : ι → ℝ}

def ratio (x y : ℝ) := Complex.exp (frequency x y * P)

def remainder (x : ι → ℝ) (u : ι → ℂ) :=
  (∑ i, ∑ j, conj (u i) * u j / (1 - ratio (x i) (x j))).re

def circleSum (x : ι → ℝ) (u : ι → ℂ) :=
  ∑ i, ∑ j, conj (u i) * u j / (Real.sin (π*(x i-x j)):ℂ)

def Cosecant (A τ : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (x b : ι → ℝ), Circular x b →
    ∀ u : ι → ℂ, ‖circleSum x u‖ + τ * total u ≤ A * W b u

@[simp] theorem ratio_self (x : ℝ) : ratio x x = 1 := by simp [ratio,frequency]

theorem ratio_conj (x y : ℝ) : conj (ratio x y) = (ratio x y)⁻¹ := by
  unfold ratio frequency
  rw [← Complex.exp_conj,← Complex.exp_neg]
  simp

omit [Fintype ι] in
theorem ratio_ne (hb : Circular x b) {i j : ι} (hij : i ≠ j) :
    ratio (x i) (x j) ≠ 1 := by
  intro h
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
  have he : x i - x j + k = 0 := by
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ (show -(Complex.I * (P:ℂ)) ≠ 0 from
      neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr P_pos.ne')))
    rw [Complex.ofReal_zero,mul_zero,Complex.ofReal_add,Complex.ofReal_intCast]
    calc
      _ = frequency (x i) (x j) * P - k * (2*π*Complex.I) := by
        unfold frequency P
        push_cast
        ring
      _ = _ := sub_eq_zero.mpr hk
  have hh := hb.sep i j hij k
  rw [he,abs_zero] at hh
  exact (hb.pos i).not_ge hh

omit [Fintype ι] in
theorem discrete_pair (x : ι → ℝ) (u : ι → ℂ) (N : ℕ) (i j : ι) :
    conj (rotate x u (P*N) i) * rotate x u (P*N) j =
      conj (u i) * u j * ratio (x i) (x j)^N := by
  rw [rotate_pair,ratio,← Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_natCast]
  congr 2
  ring

omit [Fintype ι] in
theorem one_pair [DecidableEq ι] (hb : Circular x b) (u : ι → ℂ) (N : ℕ) (i j : ι) :
    (∑ k ∈ Finset.range N, conj (rotate x u (P*k) i) * rotate x u (P*k) j) =
      (if j = i then (N:ℂ) * (mass u i:ℂ) else 0) +
      (conj (u i) * u j / (1 - ratio (x i) (x j)) -
        conj (rotate x u (P*N) i) * rotate x u (P*N) j / (1 - ratio (x i) (x j))) := by
  simp only [discrete_pair,← Finset.mul_sum]
  by_cases h : j = i
  · subst j
    simp [mass,Complex.normSq_eq_conj_mul_self,mul_comm]
  rw [if_neg h,zero_add,geom_sum_eq (ratio_ne hb (Ne.symm h))]
  rw [← sub_div,← neg_sub (ratio (x i) (x j)),div_neg]
  ring

theorem sample_error (hb : Circular x b) (u : ι → ℂ) (N : ℕ) :
    sample x u N - N * total u =
      remainder x u - remainder x (rotate x u (P*N)) := by
  classical
  have he : ((sample x u N:ℝ):ℂ) =
      (N:ℂ)*(total u:ℂ) +
      ((∑ i, ∑ j, conj (u i)*u j / (1 - ratio (x i) (x j))) -
       ∑ i, ∑ j, conj (rotate x u (P*N) i) * rotate x u (P*N) j /
          (1 - ratio (x i) (x j))) := by
    simp only [sample,energyAt,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,
      map_sum,Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.range N) (t := Finset.univ)]
    simp only [one_pair hb,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,← Finset.mul_sum,total,Complex.ofReal_sum]
  have h := congrArg Complex.re he
  simp only [Complex.ofReal_re,Complex.add_re,Complex.mul_re,Complex.natCast_re,
    Complex.ofReal_im,mul_zero,sub_zero,Complex.sub_re] at h
  unfold remainder
  linarith only [h]

theorem opposite (x : ι → ℝ) (u : ι → ℂ) :
    remainder x (rotate x (fun i => conj (u i)) P) = -remainder x u := by
  let s := ∑ i, ∑ j, conj (u i)*u j / (1-ratio (x i) (x j))
  suffices h : (∑ i, ∑ j, conj (rotate x (fun i => conj (u i)) P i) *
      rotate x (fun i => conj (u i)) P j / (1-ratio (x i) (x j))) = -conj s by
    rw [remainder,h,Complex.neg_re,Complex.conj_re]
    rfl
  simp only [s,map_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [rotate_pair,map_div₀,map_mul,map_sub,map_one,ratio_conj]
  change _ * ratio (x i) (x j) / _ = _
  have hn : ratio (x i) (x j) ≠ 0 := Complex.exp_ne_zero _
  by_cases h : ratio (x i) (x j) = 1
  · simp [h]
  field_simp [sub_ne_zero.mpr (Ne.symm h), sub_ne_zero.mpr h]
  ring

theorem reflected_error (hb : Circular x b) (u : ι → ℂ) (N : ℕ)
    (he : rotate x u (P*N) = fun i => conj (u i)) :
    sample x u (N+1) - (N+1:ℕ)*total u = 2*remainder x u := by
  rw [sample_error hb,Nat.cast_add_one,mul_add,mul_one,← rotate_rotate,he,opposite]
  ring

end WeightedHilbert.Sieve
