import WeightedHilbert.PencilModel
import Arithmetic.RegularPencilInteger

/-!
# The auxiliary rational bounds for regular lengths

We test the level 3.158112 at parameter 0.96449418. The matrix between
lengths 33 and 55 includes the rank-one term except at 42 and 43.
-/
noncomputable section
open ComplexConjugate
namespace WeightedHilbert.Regular

variable {n : ℕ}

def trial : ℝ := (testParam : ℝ) / testDen
def level : ℝ := (testLevel : ℝ) / testDen

/-- Coefficient of the rank-one term in the auxiliary tests. -/
def rankWeight (n : ℕ) (t : ℝ) : ℝ :=
  if n = 42 ∨ n = 43 then 0 else 1 / (t * ((n:ℝ)+1))

private theorem common_ok : ∀ i : Fin 55, ((i.val : ℤ) + 1) ∣ common := by
  decide +kernel

private theorem cast_divisor (i : ℤ) (hl : -55 ≤ i) (hh : i ≤ 55) :
    ((common / i : ℤ) : ℝ) = (common : ℝ) / (i : ℝ) := by
  by_cases hz : i = 0
  · simp [hz]
  apply Int.cast_div _ (Int.cast_ne_zero.mpr hz)
  rcases lt_or_gt_of_ne hz with hi | hi
  · let k : Fin 55 := ⟨(-i-1).toNat, by omega⟩
    have hk : (k.val : ℤ)+1 = -i := by dsimp [k]; omega
    simpa only [hk, neg_dvd] using common_ok k
  · let k : Fin 55 := ⟨(i-1).toNat, by omega⟩
    have hk : (k.val : ℤ)+1 = i := by dsimp [k]; omega
    simpa only [hk] using common_ok k

private theorem test_symm (n : ℕ) : Pencil.Symm n (testArray n) := by
  intro i j
  dsimp [testArray]
  constructor
  · by_cases he : i.val = j.val
    · rw [he]
    · simp only [if_neg he, if_neg (Ne.symm he)]
  · rw [show (i.val : ℤ) - j.val = -((j.val : ℤ) - i.val) by ring, Int.ediv_neg]
    ring

private def testScale (n : ℕ) : ℝ := ((n : ℝ)+1)*testParam*testDen*common

private theorem testScale_pos (n : ℕ) : 0 < testScale n := by
  unfold testScale testParam testDen common
  positivity

private theorem test_entry (hn : n ≤ 55) (i j : Fin n) :
    Pencil.entries (testArray n) i j =
      (testScale n : ℂ) * ((if i = j then ((level - trial * endWeight n i : ℝ) : ℂ) else 0)
        - Complex.I / ((grid n i - grid n j : ℝ) : ℂ)
        - (rankWeight n trial : ℂ)) := by
  have hi := cast_divisor ((i.val : ℤ)+1) (by omega) (by omega)
  have hj := cast_divisor ((n : ℤ)-i.val) (by omega) (by omega)
  have hij := cast_divisor ((i.val : ℤ)-j.val) (by omega) (by omega)
  have hq : (0:ℝ) < testDen := by norm_num [testDen]
  have hx : (0:ℝ) < testParam := by norm_num [testParam]
  have hn' : (0:ℝ) < n+1 := by positivity
  have hconst : (rankNum n : ℝ) = testScale n * rankWeight n trial := by
    unfold rankNum rankWeight
    split
    · simp
    · rw [Int.cast_mul, Int.cast_mul]
      unfold testScale trial
      field_simp
  have hd : (((n : ℝ)+1)*testParam) * ((common : ℝ)*testLevel - testParam*
      (((common : ℝ)/((i.val : ℝ)+1)) + (common : ℝ)/((n : ℝ)-i.val))) =
      testScale n * (level - trial * endWeight n i) := by
    unfold testScale endWeight level trial
    simp only [div_eq_mul_inv]
    field_simp
  have hh : grid n i - grid n j = (i.val : ℝ) - j.val := by
    unfold grid
    ring
  rw [hh]
  apply Complex.ext
  · by_cases he : i = j
    · subst j
      simp only [Pencil.entries, Pencil.embed, testArray, if_true, Int.cast_sub, Int.cast_mul,
        Int.cast_natCast, Int.cast_add, Int.cast_one, hi, hj, Complex.re_ofReal_mul,
        Complex.sub_re, Complex.ofReal_re, Complex.div_ofReal_re, Complex.I_re, zero_div,
        sub_zero]
      rw [hd, hconst, ← mul_sub]
    · have he' : i.val ≠ j.val := fun H => he (Fin.ext H)
      simp only [Pencil.entries, Pencil.embed, testArray, if_neg he', if_neg he, Int.cast_sub,
        Int.cast_zero, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re,
        Complex.div_ofReal_re, Complex.I_re, zero_div, sub_zero, Complex.zero_re, hconst]
      ring
  · simp only [Pencil.entries, Pencil.embed, testArray, Int.cast_mul, Int.cast_neg,
      Int.cast_add, Int.cast_one, Int.cast_natCast, hij, Int.cast_sub, Complex.im_ofReal_mul,
      Complex.sub_im, Complex.div_ofReal_im, Complex.I_im, Complex.ofReal_im, sub_zero]
    split <;> simp only [Complex.ofReal_im, Complex.zero_im, testScale, div_eq_mul_inv] <;> ring

private theorem test_value (hn : n ≤ 55) (u : Fin n → ℂ) :
    Pencil.value (testArray n) u = testScale n * (level * (∑ i, mass u i) -
      (H (grid n) u + trial * diag n u +
        rankWeight n trial * Complex.normSq (∑ i, u i))) := by
  have hc : Pencil.quadratic (Pencil.entries (testArray n)) u = (testScale n : ℂ) *
      (∑ i : Fin n, ∑ j : Fin n,
        ((if i = j then (((level - trial * endWeight n i) * mass u i : ℝ) : ℂ) else 0) -
          Complex.I * conj (u i) * u j / ((grid n i - grid n j : ℝ) : ℂ) -
          (rankWeight n trial : ℂ) * (conj (u i) * u j))) := by
    unfold Pencil.quadratic
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [test_entry hn]
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, if_pos rfl, Complex.ofReal_mul]
      unfold mass
      rw [Complex.normSq_eq_conj_mul_self]
      ring
    · rw [if_neg h, if_neg h]
      ring
  have hr : (∑ i : Fin n, ∑ j : Fin n, (rankWeight n trial : ℂ) * (conj (u i) * u j)) =
      (rankWeight n trial : ℂ) * ↑(Complex.normSq (∑ i, u i)) := by
    rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]
  unfold Pencil.value
  rw [hc, Complex.re_ofReal_mul]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [hr, ← Complex.ofReal_sum, Complex.sub_re, Complex.sub_re, Complex.ofReal_re,
      Complex.re_ofReal_mul, Complex.ofReal_re]
  unfold H cForm diag
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem trial_bound (hn : 0 < n) (hn' : n ≤ 55) (ht : finiteTest n)
    (u : Fin n → ℂ) (hu : u ≠ 0) :
    H (grid n) u + trial * diag n u + rankWeight n trial * Complex.normSq (∑ i, u i) <
      level * ∑ i, mass u i := by
  cases n with
  | zero => omega
  | succ k =>
    have hh := Pencil.sound_positive (test_symm (k+1)) ht u hu
    rw [test_value hn'] at hh
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (testScale_pos _)).mp hh)

end WeightedHilbert.Regular
