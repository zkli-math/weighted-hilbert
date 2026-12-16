import WeightedHilbert.BearingLocalWindowsPairs

/-!
# Passing from local tests to a band of K diagonals

On a pair of neighboring groups the auxiliary phases make every cross
term nonnegative and every within-group term zero. Keeping just the
pairs permitted by the band can only decrease that test. Each site's
price is charged once within its own group and at most twice more in
neighboring-group tests.
-/
noncomputable section
namespace WeightedHilbert.Bearing.Band.Local
open Finset ComplexConjugate
open scoped Classical

namespace Window

variable {n K : ℕ} {b x P : Fin n → ℝ} {u : Fin n → ℂ} {s : Finset (Fin n)}

lemma adjacent_im (u : Fin n → ℂ) (K t : ℕ) {i j : Fin n} (hij : i < j) :
    (conj (adjacent u K t i) * adjacent u K t j).im =
      if label K i = t ∧ label K j = t+1 then ‖u i‖ * ‖u j‖ else 0 := by
  by_cases hi : label K i = t
  · by_cases hj : label K j = t
    · simp [adjacent,hi,hj]
    by_cases hj' : label K j = t+1
    · simp [adjacent,hi,hj',Complex.mul_im]
    · simp [adjacent,hi,hj,hj']
  by_cases hi' : label K i = t+1
  · have hm : label K i ≤ label K j := Nat.div_le_div_right hij.le
    have hj : label K j ≠ t := by omega
    by_cases hj' : label K j = t+1
    · simp [adjacent,hi',hj',Complex.mul_im]
    · simp [adjacent,hi',hj,hj']
  · simp [adjacent,hi,hi']

lemma between_bound (hx : StrictMono x) (u : Fin n → ℂ) (K t : ℕ) (i j : Fin n) :
    |between x u K t i j| ≤ term x (adjacent u K t) n i j := by
  by_cases hij : i < j
  · have hd := sub_pos.mpr (hx hij)
    rw [term, if_pos ⟨hij,show j.val ≤ i.val+n by omega⟩,adjacent_im u K t hij,between]
    by_cases h : label K i = t ∧ label K j = t+1
    · rw [if_pos h,if_pos h,term]
      split_ifs
      · rw [abs_div,abs_of_pos hd,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        have hm := Complex.abs_im_le_norm (conj (u i)*u j)
        rw [norm_mul,Complex.norm_conj] at hm
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm (by norm_num)) hd.le
      · rw [abs_zero]
        positivity
    · simp [h]
  · simp [between,term,hij]

lemma local_estimate (hK : 1 ≤ K) (hx : StrictMono x)
    (ht : ∀ t : Finset (Fin n), t ⊆ s → t.card ≤ 2*K →
      ∀ v : Fin n → ℂ, OnList v t → |H x v| ≤ pay b P v)
    (hu : OnList u s) (t : ℕ) :
    |H x (slice u K t) + ∑ i, ∑ j, between x u K t i j| ≤
      2 * pay b P (slice u K t) + pay b P (slice u K (t+1)) := by
  have hc := site_count hK s t
  have hc' := site_count hK s (t+1)
  have hs : ∀ m : ℕ, sites s K m ⊆ s := fun _ => filter_subset _ _
  have hboth : (sites s K t ∪ sites s K (t+1)).card ≤ 2*K :=
    (card_union_le _ _).trans (by omega)
  have h₁ := ht _ (hs t) (by omega) _ (slice_list hu K t)
  have h₂ := ht _ (union_subset (hs t) (hs (t+1))) hboth _ (adjacent_list hu K t)
  rw [adjacent_cost] at h₂
  have hb : |∑ i, ∑ j, between x u K t i j| ≤ H x (adjacent u K t) := by
    rw [← full,partialSum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => between_bound hx u K t i j))
  apply (abs_add_le _ _).trans
  linarith only [h₁,hb,(le_abs_self _).trans h₂]

theorem three (hK : 1 ≤ K) (hx : StrictMono x) (hb : Admissible x b)
    (hP : ∀ i, 0 ≤ P i)
    (ht : ∀ t : Finset (Fin n), t ⊆ s → t.card ≤ 2*K →
      ∀ v : Fin n → ℂ, OnList v t → |H x v| ≤ pay b P v)
    (hu : OnList u s) :
    |partialSum x u K| ≤ 3 * pay b P u := by
  rw [decomposition hK]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum fun t _ => local_estimate hK hx ht hu t)
  rw [sum_add_distrib,← Finset.mul_sum,total_price b P u K (le_refl n)]
  linarith only [next_price hb hP u K]

end Window

theorem windows : Windows := by
  refine ⟨3,by norm_num,?_⟩
  intro n K x b hK hx hb s P hP ht u hu
  exact Window.three hK hx hb hP ht hu

end WeightedHilbert.Bearing.Band.Local
