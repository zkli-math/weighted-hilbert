import Arithmetic.RegularEntrancePolynomial
import WeightedHilbert.RegularEntranceUnroll

/-!
# Dividing out the double zero

The rational residual has no singularity at zero. The first-order
terms cancel by reflection, while the constant terms are bounded by
the exact total moment from Section 8.1.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.RegularEntrance
open Stopping Regular

variable {n : ℕ} {m : Fin n → ℝ} {D y : ℝ}

/-- The residual with the singularity removed. -/
def residual (n j B C T y : ℝ) : ℝ :=
  (coefficients n j B C T).eval y / (1+j*y)^5

set_option maxHeartbeats 800000 in
theorem residual_identity (n j B C T y : ℝ) (h : 1+j*y ≠ 0) :
    G n j B C T y = B + ((n-1-2*j)*B+C)*y + y^2*residual n j B C T y := by
  unfold G residual
  have he : 1+y*j ≠ 0 := by rwa [mul_comm y j]
  field_simp [h, he]
  simp only [coefficients, Quartic.eval]
  ring

def errorTerm (m : Fin n → ℝ) (i : Fin n) (y : ℝ) : ℝ :=
  residual n i.val (moment m i) (linear m i) (cubic m i) y

private def slope (m : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((n:ℝ)-1-2*i.val)*moment m i + linear m i

lemma sum_slope (m : Fin n → ℝ) : ∑ i, slope m i = 0 := by
  have he : (∑ i, slope m i) = ∑ i, -slope m i := by
    apply Fintype.sum_equiv Fin.revPerm
    intro i
    change slope m i = -slope m i.rev
    have h : i.val + 1 ≤ n := i.isLt
    simp only [slope, moment_rev, linear_rev, Fin.val_rev, Nat.cast_sub h, Nat.cast_add,
      Nat.cast_one]
    ring
  rw [Finset.sum_neg_distrib] at he
  linarith

/-- The constant and quadratic terms are the only ones left after summing. -/
theorem sum_terms (m : Fin n → ℝ) (hy : 0 ≤ y) :
    (∑ i, terms m i y) = (∑ i, moment m i) + y^2 * ∑ i, errorTerm m i y := by
  have he (i : Fin n) :
      terms m i y = moment m i + slope m i * y + y^2 * errorTerm m i y :=
    residual_identity _ _ _ _ _ _ (by positivity)
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_slope, zero_mul, add_zero]

theorem small_entry_of_residual (hm : ∀ i, 0 < m i) (href : ∀ i, m i.rev = m i)
    (hint : ∀ i, IntegrableOn (K m i) (Ioi 0))
    (hB : ∑ j, moment m j ≤ ((n:ℝ)+1)*D)
    (hs : ∀ y ∈ Icc (0 : ℝ) (1/200), ∑ j, errorTerm m j y ≤ 0)
    (i : Fin n) (hi : i.val = 0) (hy : y ∈ Ioc (0 : ℝ) (1/200)) :
    (1-y) * B (ray m D i) (ray m D i.rev) y 1 ≤ D := by
  refine small_entry_of_terms hm href hint i hi ⟨hy.1, by linarith [hy.2]⟩ ?_
  rw [sum_terms m hy.1.le]
  exact (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) (hs y ⟨hy.1.le, hy.2⟩))).trans hB

/-- In particular the exact grid inputs replace the total zeroth-moment
assumption, including the two equality cases. -/
theorem small_entry {u : Fin n → ℂ} {a : ℝ}
    (hmax : IsPhaseMax (grid n) 1 u) (hm : ∀ i, 0 < mass u i)
    (href : ∀ i, mass u i.rev = mass u i) (hE : (∑ i, u i).re ≤ a * ((n : ℝ) + 1))
    (hs : ∀ y ∈ Icc (0 : ℝ) (1/200), ∑ j, errorTerm (mass u) j y ≤ 0)
    (i : Fin n) (hi : i.val = 0) (hy : y ∈ Ioc (0 : ℝ) (1/200)) :
    (1-y) * B (ray (mass u) (2*Real.pi*a) i) (ray (mass u) (2*Real.pi*a) i.rev) y 1 ≤
      2*Real.pi*a := by
  refine small_entry_of_residual hm href (K_int hmax hm) ?_ hs i hi hy
  rw [sum_moment hmax hm href, ← (reserve_integral hmax).2]
  exact reserve_bound hmax hE

end WeightedHilbert.RegularEntrance
