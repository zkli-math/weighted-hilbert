import WeightedHilbert.CircleRoots

/-!
# The cost of the cut

Sum the squares of the geometric sums 1+q+...+q^(m-1)
over all the roots of a fixed phase. Only the diagonal contributes.
-/
noncomputable section
open Finset Real ComplexConjugate
open scoped Classical
namespace WeightedHilbert.Sieve.Lift
open Dirichlet
variable {ι : Type} [Fintype ι] {x b : ι → ℝ} {m n : ℕ} {a τ A : ℝ}

lemma orthogonal_zero (x : ℝ) {i j : ℕ} (h : i < j) (hj : j < m) :
    ∑ l : Fin m, conj (root x l ^ i) * (root x l ^ j) = 0 := by
  have ht (l : Fin m) : conj (root x l ^ i) * (root x l ^ j) = root x l ^ (j-i) := by
    rw [map_pow,show conj (root x l) = (root x l)⁻¹ from unit_conj _,inv_pow,
      inv_mul_eq_div,pow_sub₀ _ (root_ne x l) h.le,div_eq_mul_inv]
  simp_rw [ht]
  exact moments _ (by omega) (by omega)

lemma orthogonal (x : ℝ) {i j : ℕ} (hi : i < m) (hj : j < m) :
    ∑ l : Fin m, conj (root x l ^ i) * (root x l ^ j) =
      if i = j then (m:ℂ) else 0 := by
  rcases lt_trichotomy i j with h|h|h
  · rw [if_neg h.ne]; exact orthogonal_zero x h hj
  · subst j
    simp only [if_true,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
      norm_pow,norm_root,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp
  · rw [if_neg h.ne']
    have he := congrArg (starRingEnd ℂ) (orthogonal_zero x h hi)
    simpa only [map_sum,map_mul,starRingEnd_self_apply,map_zero,mul_comm] using he

lemma poly_mass (x : ℝ) (m : ℕ) :
    ∑ l : Fin m, ‖∑ i ∈ range m, root x l ^ i‖^2 = (m:ℝ)^2 := by
  have he (i : ℕ) (hi : i ∈ range m) :
      ∑ l : Fin m, ∑ j ∈ range m, conj (root x l ^ i) * (root x l ^ j) = (m:ℂ) := by
    rw [sum_comm]
    apply (sum_congr (s₂ := range m) (g := fun j => if i = j then (m:ℂ) else 0)
      rfl (fun j hj => orthogonal x (mem_range.mp hi) (mem_range.mp hj))).trans
    simp [hi]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,
    map_sum,Finset.sum_mul_sum]
  rw [sum_comm]
  rw [sum_congr rfl he]
  simp [nsmul_eq_mul,sq]

lemma avoids {x : ℝ} (hx : unit x ≠ 1) (l : Fin m) : root x l ≠ 1 := by
  intro h
  exact hx (by rw [← root_pow x l,h,one_pow])

lemma root_sq_sum {x : ℝ} (hx : unit x ≠ 1) (m : ℕ) :
    (∑ l : Fin m, (2/‖1-root x l‖)^2) = 4 * (m:ℝ)^2 / ‖1-unit x‖^2 := by
  have h (l : Fin m) : (2/‖1-root x l‖)^2 =
      4 * ‖∑ i ∈ range m, root x l ^ i‖^2 / ‖1-unit x‖^2 := by
    have hv := congrArg (fun z : ℂ => ‖z‖) (geom_sum_mul_neg (root x l) m)
    simp only [norm_mul,root_pow] at hv
    have hu : ‖1-unit x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx.symm)
    have hr : ‖1-root x l‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (avoids hx l).symm)
    field_simp
    linarith only [congrArg (fun v => v^2) hv]
  simp_rw [h]
  rw [← sum_div,← mul_sum,poly_mass]

end WeightedHilbert.Sieve.Lift
