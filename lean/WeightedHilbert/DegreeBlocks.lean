import WeightedHilbert.DegreeTensor
import WeightedHilbert.AlgebraicSpan

/-!
# Integer forms of the two systems

For length n, adjoin -i (sum u)/((n+1)t) as the last coordinate.
The equation at the last index of the system recovers this quantity.
The two multipliers 44 and 43 clear the denominators with the same
final scale for the common parameter.
-/
noncomputable section
namespace WeightedHilbert.Degree
open Finset

abbrev Nodes (n : ℕ) := Option (Fin n)

def fac : ℤ := Nat.factorial 42

def numerator {n : ℕ} (i : Fin n) : ℤ := ((i.val:ℤ)+1)*(n-i.val : ℤ)

def inverseInt {n : ℕ} (i j : Fin n) : ℤ := fac / ((i.val:ℤ)-j.val)

def block (n : ℕ) (k : ℤ) : Block (Nodes n) where
  d
    | none => 0
    | some i => k * fac * numerator i
  A := Matrix.of fun
    | none, none => 0
    | none, some _ => k * fac
    | some i, none => k * fac * numerator i
    | some i, some j => k * numerator i * inverseInt i j

abbrev left : Block (Nodes 42) := block 42 44
abbrev right : Block (Nodes 43) := block 43 43

variable {n : ℕ}

lemma inverse_cast (hn : n ≤ 43) (i j : Fin n) :
    (inverseInt i j:ℂ) = (fac:ℂ)/((i.val:ℂ) - j.val) := by
  by_cases h : i.val = j.val
  · simp [inverseInt,h]
  have he : (i.val:ℤ)-j.val ≠ 0 := by omega
  have hd : (i.val:ℤ)-j.val ∣ fac := by
    rw [← Int.natAbs_dvd_natAbs,fac,Int.natAbs_natCast]
    exact Nat.dvd_factorial (Int.natAbs_pos.mpr he) (by omega)
  have hm := congrArg (Int.cast : ℤ → ℂ) (Int.ediv_mul_cancel hd)
  rw [Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at hm
  exact (eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast h))).mpr hm

lemma weight_cancel (i : Fin n) :
    (numerator i:ℂ)*(endWeight n i:ℂ) = (n:ℂ)+1 := by
  have h1 : (i.val:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero i.val)
  have h2 : (n:ℂ)-i.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast i.isLt.ne')
  unfold numerator endWeight
  push_cast
  field_simp
  ring

lemma cancel_row (hn : n ≤ 43) (k : ℤ) (u : Fin n → ℂ) (i : Fin n) :
    Complex.I * (∑ j, ((block n k).A (some i) (some j):ℂ) * u j) =
      k * (fac:ℂ) * (numerator i:ℂ) * Algebraic.action u i := by
  simp only [Algebraic.action,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [block,Matrix.of_apply,Int.cast_mul,inverse_cast hn,
    Algebraic.entry,grid, add_sub_add_right_eq_sub]
  push_cast
  ring

def augment (a : ℂ) (u : Fin n → ℂ) : Nodes n → ℂ
  | none => -Complex.I * (Algebraic.mean u/a)
  | some i => u i

theorem block_solution {a μ : ℂ} {u : Fin n → ℂ} {k : ℤ}
    (hn : n ≤ 43) (ha : a ≠ 0) (he : Algebraic.Equation a μ u) :
    (block n k).Solves Complex.I (k*(fac:ℂ)*((n:ℂ)+1)*a) μ (augment a u) := by
  rintro (_|i)
  · rw [Fintype.sum_option]
    simp only [block, Matrix.of_apply, augment, Int.cast_zero, zero_mul, mul_zero, zero_add,
      zero_sub,Int.cast_mul,← Finset.mul_sum,Algebraic.mean]
    have hn₁ : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    field_simp
  · rw [Fintype.sum_option,mul_add Complex.I]
    simp only [augment]
    rw [cancel_row hn]
    simp only [block, Matrix.of_apply,Int.cast_mul]
    have hw := weight_cancel i
    linear_combination k*(fac:ℂ)*(numerator i:ℂ) * he i +
      k*(fac:ℂ)*a*u i * hw + k*(fac:ℂ)*(numerator i:ℂ)*(Algebraic.mean u/a) * Complex.I_sq

theorem block_at_curve (hn : 0 < n) (hn' : n ≤ 43) {a μ : ℝ} (ha : 0 < a)
    (he : curve n a = μ) (k : ℤ) :
    ∃ U, U ≠ 0 ∧ (block n k).Solves Complex.I (k*(fac:ℂ)*((n:ℂ)+1)*a) μ U := by
  obtain ⟨u,hu,h⟩ := Algebraic.equation_at_curve hn he
  refine ⟨augment a u, ?_, block_solution hn' (Complex.ofReal_ne_zero.mpr ha.ne') h⟩
  exact fun hv => hu (funext fun i => congrFun hv (some i))

end WeightedHilbert.Degree
