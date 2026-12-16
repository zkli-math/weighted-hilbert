import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Multiset.Fintype
import WeightedHilbert.Identities

/-!
# Factorization of the normalized Cauchy sum

The numerator is monic and its next coefficient records the sum of the
sites and the residues. All roots are retained with multiplicity, including
real factors that can cancel against the denominator.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace WeightedHilbert.LogIntegral

variable {ι : Type} [Fintype ι]

def denom (x : ι → ℝ) (s : Finset ι) : ℂ[X] :=
  ∏ j ∈ s, (X - C (x j : ℂ))

def lowerTerms (x : ι → ℝ) (u : ι → ℂ) : ℂ[X] :=
  ∑ i, C (Complex.I * u i) * denom x (Finset.univ.erase i)

def numerator (x : ι → ℝ) (u : ι → ℂ) : ℂ[X] :=
  denom x Finset.univ + lowerTerms x u

omit [Fintype ι] in
lemma denom_monic (x : ι → ℝ) (s : Finset ι) : (denom x s).Monic :=
  monic_prod_X_sub_C (fun j => (x j : ℂ)) s

omit [Fintype ι] in
lemma denom_degree (x : ι → ℝ) (s : Finset ι) : (denom x s).natDegree = s.card :=
  natDegree_finset_prod_X_sub_C_eq_card s (fun j => (x j : ℂ))

lemma lowerTerms_degree (x : ι → ℝ) (u : ι → ℂ) :
    (lowerTerms x u).natDegree ≤ Fintype.card ι - 1 := by
  unfold lowerTerms
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [denom_degree, Finset.card_erase_of_mem hi, Finset.card_univ]

lemma lowerTerms_coeff (x : ι → ℝ) (u : ι → ℂ) :
    (lowerTerms x u).coeff (Fintype.card ι - 1) = Complex.I * ∑ i, u i := by
  unfold lowerTerms
  rw [finset_sum_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_C_mul]
  have h := (denom_monic x (Finset.univ.erase i)).coeff_natDegree
  rw [denom_degree, Finset.card_erase_of_mem hi, Finset.card_univ] at h
  rw [h, mul_one]

lemma numerator_data [Nonempty ι] (x : ι → ℝ) (u : ι → ℂ) :
    (numerator x u).Monic ∧ (numerator x u).natDegree = Fintype.card ι ∧
      (numerator x u).nextCoeff = -(∑ i, (x i : ℂ)) + Complex.I * ∑ i, u i := by
  have hp : 0 < Fintype.card ι := Fintype.card_pos
  have hlt : (lowerTerms x u).natDegree < (denom x Finset.univ).natDegree := by
    rw [denom_degree, Finset.card_univ]
    exact lt_of_le_of_lt (lowerTerms_degree x u) (Nat.sub_lt hp Nat.one_pos)
  have hd : (numerator x u).natDegree = Fintype.card ι := by
    rw [numerator, natDegree_add_eq_left_of_natDegree_lt hlt, denom_degree, Finset.card_univ]
  refine ⟨(denom_monic x _).add_of_left (degree_lt_degree hlt), hd, ?_⟩
  have hc := prod_X_sub_C_coeff_card_pred Finset.univ (fun i => (x i : ℂ))
    (by rwa [Finset.card_univ])
  rw [Finset.card_univ] at hc
  rw [nextCoeff, hd, if_neg hp.ne', numerator, coeff_add, lowerTerms_coeff]
  exact congrArg (fun z => z + Complex.I * ∑ i, u i) hc

omit [Fintype ι] in
lemma denom_eval (x : ι → ℝ) (s : Finset ι) (z : ℂ) :
    (denom x s).eval z = ∏ j ∈ s, (z - (x j : ℂ)) := by
  simp only [denom, eval_prod, eval_sub, eval_X, eval_C]

lemma numerator_eval (x : ι → ℝ) (u : ι → ℂ) (z : ℂ) (hz : ∀ i, z ≠ x i) :
    (numerator x u).eval z = cauchy x u 1 z * ∏ i, (z - (x i : ℂ)) := by
  rw [numerator, lowerTerms, eval_add, denom_eval, eval_finset_sum, cauchy, Complex.ofReal_one,
      add_mul, one_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [eval_mul, eval_C, denom_eval, ← Finset.mul_prod_erase _ (fun j => z - (x j : ℂ)) hi]
  have h : z - (x i : ℂ) ≠ 0 := sub_ne_zero.mpr (hz i)
  field_simp

lemma eval_monic_prod_roots {P : ℂ[X]} (hp : P.Monic) (z : ℂ) :
    P.eval z = ∏ w : P.roots, (z - (w : ℂ)) := by
  have hc := splits_iff_card_roots.mp (IsAlgClosed.splits P)
  have h := congrArg (eval z) (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp hc)
  rw [eval_multiset_prod, Multiset.map_map] at h
  rw [← h, Finset.prod_eq_multiset_prod, Multiset.map_univ P.roots (fun w => z - w)]
  simp

lemma factorization [Nonempty ι] (x : ι → ℝ) (u : ι → ℂ)
    (hz : ∀ z : ℂ, 0 < z.im → cauchy x u 1 z ≠ 0) :
    ∃ m : Multiset ℂ, m.card = Fintype.card ι ∧
      m.sum = (∑ i, (x i : ℂ)) - Complex.I * ∑ i, u i ∧
      (∀ w ∈ m, w.im ≤ 0) ∧
      ∀ z : ℂ, (∀ i, z ≠ x i) →
        cauchy x u 1 z * (∏ i, (z - (x i : ℂ))) = ∏ w : m, (z - (w : ℂ)) := by
  obtain ⟨hm, hd, hn⟩ := numerator_data x u
  have hs := IsAlgClosed.splits (numerator x u)
  refine ⟨(numerator x u).roots, (splits_iff_card_roots.mp hs).trans hd, ?_, ?_, ?_⟩
  · rw [nextCoeff_eq_neg_sum_roots_of_monic_of_splits hm hs] at hn
    exact neg_injective (hn.trans (by ring))
  · intro w hw
    by_contra! hwpos
    have hneq (i : ι) : w ≠ (x i : ℂ) := by
      intro h
      rw [h, Complex.ofReal_im] at hwpos
      exact lt_irrefl _ hwpos
    have he : (numerator x u).eval w = 0 := (mem_roots hm.ne_zero).mp hw
    rw [numerator_eval x u w hneq] at he
    exact mul_ne_zero (hz w hwpos)
      (Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (hneq i))) he
  · intro z hneq
    rw [← numerator_eval x u z hneq, eval_monic_prod_roots hm]

end WeightedHilbert.LogIntegral
