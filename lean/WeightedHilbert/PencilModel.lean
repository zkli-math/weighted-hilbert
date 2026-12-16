import WeightedHilbert.PencilSound

/-!
# Exact relation between the integer array and the finite model
-/
noncomputable section
open ComplexConjugate
namespace WeightedHilbert.Pencil

variable {n : ℕ}

theorem multiple_ok : ∀ i : Fin 43, ((i.val : ℤ) + 1) ∣ multiple := by
  decide +kernel

theorem cast_divisor (i : ℤ) (hl : -43 ≤ i) (hh : i ≤ 43) :
    ((multiple / i : ℤ) : ℝ) = (multiple : ℝ) / (i : ℝ) := by
  by_cases hz : i = 0
  · simp [hz]
  apply Int.cast_div _ (Int.cast_ne_zero.mpr hz)
  rcases lt_or_gt_of_ne hz with hi | hi
  · let k : Fin 43 := ⟨(-i-1).toNat, by omega⟩
    have hk : (k.val : ℤ)+1 = -i := by dsimp [k]; omega
    simpa only [hk, neg_dvd] using multiple_ok k
  · let k : Fin 43 := ⟨(i-1).toNat, by omega⟩
    have hk : (k.val : ℤ)+1 = i := by dsimp [k]; omega
    simpa only [hk] using multiple_ok k

theorem start_symm (n : ℕ) (x z q m : ℤ) : Symm n (start n x z q m) := by
  intro i j
  dsimp [start]
  constructor
  · by_cases he : i.val = j.val
    · rw [he]
    · simp only [if_neg he, if_neg (Ne.symm he)]
  · rw [show (i.val : ℤ) - j.val = -((j.val : ℤ) - i.val) by ring, Int.ediv_neg]
    ring

def scale (n : ℕ) (x q : ℤ) : ℝ := ((n : ℝ)+1)*x*q*multiple

theorem scale_pos (n : ℕ) {x q : ℤ} (hx : 0 < x) (hq : 0 < q) : 0 < scale n x q := by
  unfold scale multiple
  positivity

theorem start_entry (hn : n ≤ 43) (x z q : ℤ) (hx : 0 < x) (hq : 0 < q)
    (i j : Fin n) :
    entries (start n x z q multiple) i j =
      (scale n x q : ℂ) * ((if i = j then
        (((z : ℝ)/q - (x : ℝ)/q * endWeight n i : ℝ) : ℂ) else 0)
        - Complex.I / ((grid n i - grid n j : ℝ) : ℂ)
        - ((1 / (((x : ℝ)/q) * ((n : ℝ)+1)) : ℝ) : ℂ)) := by
  have hi := cast_divisor ((i.val : ℤ)+1) (by omega) (by omega)
  have hj := cast_divisor ((n : ℤ)-i.val) (by omega) (by omega)
  have hij := cast_divisor ((i.val : ℤ)-j.val) (by omega) (by omega)
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hn' : (0:ℝ) < n+1 := by positivity
  have hconst : (q : ℝ)*q*multiple =
      scale n x q * (1 / (((x : ℝ)/q) * ((n : ℝ)+1))) := by
    unfold scale
    field_simp
  have hd : (((n : ℝ)+1)*x) * ((multiple : ℝ)*z - x*
      (((multiple : ℝ)/((i.val : ℝ)+1)) + (multiple : ℝ)/((n : ℝ)-i.val))) =
      scale n x q * ((z : ℝ)/q - (x : ℝ)/q * endWeight n i) := by
    unfold scale endWeight
    simp only [div_eq_mul_inv]
    field_simp
  have hh : grid n i - grid n j = (i.val : ℝ) - j.val := by
    unfold grid
    ring
  rw [hh]
  apply Complex.ext
  · by_cases he : i = j
    · subst j
      simp only [entries, embed, start, if_true, Int.cast_sub, Int.cast_mul,
        Int.cast_natCast, Int.cast_add, Int.cast_one, hi, hj, Complex.re_ofReal_mul,
        Complex.sub_re, Complex.ofReal_re, Complex.div_ofReal_re, Complex.I_re, zero_div,
        sub_zero]
      rw [hd, hconst, ← mul_sub]
    · have he' : i.val ≠ j.val := fun H => he (Fin.ext H)
      simp only [entries, embed, start, if_neg he', if_neg he, Int.cast_sub, Int.cast_zero,
        Int.cast_mul, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re,
        Complex.div_ofReal_re, Complex.I_re, zero_div, sub_zero, Complex.zero_re, hconst]
      ring
  · simp only [entries, embed, start, Int.cast_mul, Int.cast_neg, Int.cast_add, Int.cast_one,
      Int.cast_natCast, hij, Int.cast_sub, Complex.im_ofReal_mul, Complex.sub_im,
      Complex.div_ofReal_im, Complex.I_im, Complex.ofReal_im, sub_zero]
    split <;> simp only [Complex.ofReal_im, Complex.zero_im, scale, div_eq_mul_inv] <;> ring

theorem model_value {a : Table} {s t z : ℝ} (u : Fin n → ℂ)
    (he : ∀ i j : Fin n, entries a i j =
      (s : ℂ) * ((if i = j then ((z - t * endWeight n i : ℝ) : ℂ) else 0)
        - Complex.I / ((grid n i - grid n j : ℝ) : ℂ)
        - ((1 / (t * ((n : ℝ)+1)) : ℝ) : ℂ))) :
    value a u = s * (z * (∑ i, mass u i) - model n t u) := by
  let r : ℝ := 1 / (t * ((n : ℝ)+1))
  have hc : quadratic (entries a) u = (s : ℂ) *
      (∑ i : Fin n, ∑ j : Fin n,
        ((if i = j then (((z - t * endWeight n i) * mass u i : ℝ) : ℂ) else 0) -
          Complex.I * conj (u i) * u j / ((grid n i - grid n j : ℝ) : ℂ) -
          (r : ℂ) * (conj (u i) * u j))) := by
    unfold quadratic
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [he]
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, if_pos rfl, Complex.ofReal_mul]
      unfold mass r
      rw [Complex.normSq_eq_conj_mul_self]
      ring
    · rw [if_neg h, if_neg h]
      unfold r
      ring
  have hr : (∑ i : Fin n, ∑ j : Fin n, (r : ℂ) * (conj (u i) * u j)) =
      (r : ℂ) * ↑(Complex.normSq (∑ i, u i)) := by
    rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]
  unfold value
  rw [hc, Complex.re_ofReal_mul]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [hr, ← Complex.ofReal_sum, Complex.sub_re, Complex.sub_re, Complex.ofReal_re,
      Complex.re_ofReal_mul, Complex.ofReal_re]
  unfold model H cForm diag r
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem start_value (hn : n ≤ 43) (x z q : ℤ) (hx : 0 < x) (hq : 0 < q)
    (u : Fin n → ℂ) :
    value (start n x z q multiple) u =
      scale n x q * ((z : ℝ)/q * (∑ i, mass u i) - model n ((x : ℝ)/q) u) :=
  model_value u (start_entry hn x z q hx hq)

theorem strict_of_check {k : ℕ} (hn : k+1 ≤ 43) (x z q : ℤ) (hx : 0 < x) (hq : 0 < q)
    (ok : verify true (start (k+1) x z q multiple) k = true) :
    Strict (k+1) ((x : ℝ)/q) ((z : ℝ)/q) := by
  intro u hu
  have hh := sound_positive (start_symm _ _ _ _ _) ok u hu
  rw [start_value hn x z q hx hq] at hh
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (scale_pos _ hx hq)).mp hh)

theorem exceeds_of_check {k : ℕ} (hn : k+1 ≤ 43) (x z q : ℤ) (hx : 0 < x) (hq : 0 < q)
    (ok : verify false (start (k+1) x z q multiple) k = true) :
    Exceeds (k+1) ((x : ℝ)/q) ((z : ℝ)/q) := by
  obtain ⟨u,hu⟩ := sound_negative (start_symm _ _ _ _ _) ok
  rw [start_value hn x z q hx hq] at hu
  refine ⟨u, sub_neg.mp (lt_of_mul_lt_mul_left ?_ (scale_pos (k+1) hx hq).le)⟩
  rw [mul_zero]
  exact hu

end WeightedHilbert.Pencil
