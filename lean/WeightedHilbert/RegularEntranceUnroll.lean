import WeightedHilbert.RegularEntranceSmallJ

/-!
# Unrolling the entrance price

Here site numbers start at zero. Multiplication of the exact price by
the two positive factors yields the functions G in the alternative
entrance check described in secondary/README.md.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.RegularEntrance
open Stopping Regular

variable {n : ℕ} {m : Fin n → ℝ} {D y : ℝ}

/-- The cubic upper bound, with T = (20/3)m_i M. -/
def G (n j B C T y : ℝ) : ℝ :=
  (1-y)*(1+n*y)/(1+j*y)^2 *
    (B + C * (y/(1+j*y)) + T * (y/(1+j*y))^3)

def cubic (m : Fin n → ℝ) (i : Fin n) : ℝ := 20/3 * m i * ∑ j, m j

def terms (m : Fin n → ℝ) (i : Fin n) (y : ℝ) : ℝ :=
  G n i.val (moment m i) (linear m i) (cubic m i) y

private def unitTerm (m : Fin n → ℝ) (i : Fin n) (y : ℝ) : ℝ :=
  y / (1 + i.val*y)^2 * J₀ m i (y/(1+i.val*y))

private lemma shift (i : Fin n) (hi : i.val = 0) (j : Fin n) (hy : 0 < y) :
    1+j.val*y = (1+y) * (1 + (grid n j - grid n i - 1)*(y/(1+y))) := by
  simp only [grid, hi, Nat.cast_zero]
  field_simp
  ring

private lemma shifted_price (m : Fin n → ℝ) (D : ℝ) (i : Fin n) (hi : i.val = 0)
    (hy : 0 < y) :
    1/(1+y) * P m D i (y/(1+y)) =
      D/(1+n*y) + ∑ j ∈ Finset.univ.erase i, unitTerm m j y := by
  have hc : 1+n*y = (1+y) * (1 + ((n : ℝ) - 1 - i.val)*(y/(1+y))) := by
    rw [hi, Nat.cast_zero]
    field_simp
    ring
  rw [P, mul_add, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    if_neg (lt_irrefl i), zero_add, Finset.mul_sum]
  congr 1
  · rw [hc, div_mul_eq_div_div]
    ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hji := (Finset.mem_erase.mp hj).1
    have hij : i < j := by
      have h : j.val ≠ i.val := fun e => hji (Fin.ext e)
      exact Fin.lt_def.mpr (by omega)
    simp only [if_pos hij, unitTerm, shift i hi j hy, mul_pow, div_mul_eq_div_div]
    rw [sq (1+y), div_mul_eq_div_div]
    ring

/-- The exact formula for entry at the first site. -/
theorem unroll (m : Fin n → ℝ) (D : ℝ) (i : Fin n) (hi : i.val = 0)
    (hy : 0 < y) :
    B (ray m D i) (ray m D i.rev) y 1 =
      D/(1+n*y) + ∑ j, y / (1 + j.val*y)^2 * J₀ m j (y/(1+j.val*y)) := by
  rw [B, J_one]
  change y * J₀ m i y + 1/(1+y) * P m D i (y/(1+y)) =
    D/(1+n*y) + ∑ j, unitTerm m j y
  rw [shifted_price m D i hi hy, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    show unitTerm m i y = y * J₀ m i y by simp [unitTerm, hi]]
  ring

private lemma term_bound (hm : ∀ i, 0 < m i) (href : ∀ i, m i.rev = m i)
    (hint : ∀ i, IntegrableOn (K m i) (Ioi 0)) (i : Fin n) (hy : y ∈ Ioc (0 : ℝ) 1) :
    (1-y)*(1+n*y) * unitTerm m i y ≤ y * terms m i y := by
  have hy' := hy.1
  have hs := smallJ hm href hint i (show 0 < y/(1+i.val*y) by positivity)
  have hl : 0 ≤ 1-y := sub_nonneg.mpr hy.2
  have h := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ (1-y)*(1+n*y)*(y/(1+i.val*y)^2) by positivity)
  unfold unitTerm terms cubic G
  rw [← mul_assoc]
  exact h.trans_eq (by ring)

/-- The sole remaining test is a sum of rational functions. -/
theorem small_entry_of_terms (hm : ∀ i, 0 < m i) (href : ∀ i, m i.rev = m i)
    (hint : ∀ i, IntegrableOn (K m i) (Ioi 0))
    (i : Fin n) (hi : i.val = 0) (hy : y ∈ Ioc (0 : ℝ) 1)
    (hs : ∑ j, terms m j y ≤ ((n:ℝ)+1)*D) :
    (1-y) * B (ray m D i) (ray m D i.rev) y 1 ≤ D := by
  have hp := hy.1
  have hh : 0 < 1+n*y := by positivity
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun j _ => term_bound hm href hint j hy)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hb
  rw [unroll m D i hi hp]
  change (1-y) * (D/(1+n*y) + ∑ j, unitTerm m j y) ≤ D
  apply (mul_le_mul_iff_right₀ hh).mp
  rw [← mul_assoc, mul_comm (1+n*y), mul_add, mul_assoc, mul_div_cancel₀ _ hh.ne']
  linarith only [hb, mul_le_mul_of_nonneg_left hs hp.le]

end WeightedHilbert.RegularEntrance
