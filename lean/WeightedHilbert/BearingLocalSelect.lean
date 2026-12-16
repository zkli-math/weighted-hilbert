import WeightedHilbert.BearingLocalSelectAverage

/-!
# Restricting to one site of each marked block

Averaging the signed sum over all restrictions kills the same-block
terms. Each remaining pair occurs in a fraction 1/43² of the sums,
while each site occurs in a fraction 1/43 of the payments.
-/
noncomputable section
open Finset
open scoped Classical
namespace WeightedHilbert.Bearing.Band.Local

namespace Draw
variable {n : ℕ} {b : Fin n → ℝ}

lemma payment (b P : Fin n → ℝ) (u : Fin n → ℂ) :
    43 * (∑ l : Labels n, pay b P (masked b u l)) = count n * pay b P u := by
  unfold pay
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have he (l : Labels n) : Profile.sizeOf b (masked b u l) i * P i =
      if l (key b i) = code i then Profile.sizeOf b u i * P i else 0 := by
    by_cases h : l (key b i) = code i <;> simp [Profile.sizeOf,mass,masked,h]
  simp_rw [he]
  exact one _ _ _

lemma masked_term (x b : Fin n → ℝ) (u : Fin n → ℂ) (K : ℕ) (i j : Fin n)
    (l : Labels n) :
    term x (masked b u l) K i j =
      if l (key b i) = code i then
        (if l (key b j) = code j then term x u K i j else 0) else 0 := by
  by_cases hi : l (key b i) = code i
  · by_cases hj : l (key b j) = code j <;> simp [term,masked,hi,hj]
  simp [term,masked,hi]

lemma pair (hb : ∀ i, 0 < b i) (x : Fin n → ℝ) (u : Fin n → ℂ) (K : ℕ)
    (i j : Fin n) :
    43^2 * (∑ l : Labels n, term x (masked b u l) K i j) =
      count n * Out.remainder x b u K i j := by
  by_cases hij : i = j
  · subst j
    simp [Out.remainder,term]
  simp_rw [masked_term]
  by_cases h : Out.Same b i j
  · have he (l : Labels n) :
        (if l (key b i) = code i then
          (if l (key b j) = code j then term x u K i j else 0) else 0) = 0 := by
      split_ifs with hi hj
      · exact (single hb l i (site_mem.mpr hi) j (site_mem.mpr hj) hij h).elim
      all_goals rfl
    simp only [he,sum_const_zero,Out.remainder,if_pos h,mul_zero]
  rw [Out.remainder,if_neg h]
  exact two (key_ne hb hij h) _ _ _

lemma cross_sum (hb : ∀ i, 0 < b i) (x : Fin n → ℝ) (u : Fin n → ℂ) (K : ℕ) :
    43^2 * (∑ l : Labels n, partialSum x (masked b u l) K) =
      count n * (partialSum x u K - grouped x b u K) := by
  rw [Out.diff_eq hb]
  unfold partialSum
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,mul_sum,mul_sum]
  exact sum_congr rfl fun j _ => pair hb x u K i j

end Draw

/-- The reduction costs a factor of 43 for every truncation width. -/
theorem select : Select := by
  refine ⟨43,by norm_num,?_⟩
  intro n K x b _ _ hb P _ h u
  have h₁ := sum_le_sum (s := univ) fun l _ =>
    h (Draw.sites b l) (Draw.single hb.pos l) (Draw.masked b u l) (Draw.onList b u l)
  have h₂ := (abs_sum_le_sum_abs _ _).trans h₁
  apply (mul_le_mul_iff_right₀ (Draw.count_pos n)).mp
  calc
    _ = |Draw.count n * (partialSum x u K - grouped x b u K)| := by
      rw [abs_mul,abs_of_pos (Draw.count_pos n)]
    _ = 43^2 * |∑ l : Draw.Labels n, partialSum x (Draw.masked b u l) K| := by
      rw [← Draw.cross_sum hb.pos,abs_mul,abs_of_nonneg (sq_nonneg _)]
    _ ≤ 43^2 * ∑ l : Draw.Labels n, pay b P (Draw.masked b u l) :=
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = _ := by rw [sq,mul_assoc,Draw.payment]; ring

end WeightedHilbert.Bearing.Band.Local
