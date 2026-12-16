import WeightedHilbert.SylvesterColumns

/-!
# Vanishing of a specialized resultant

Invertibility gives a Bézout identity by solving for the constant
polynomial. Conversely, a kernel vector for coprime polynomials would
give multipliers of degrees too small for their required divisibilities.
-/
noncomputable section
open Polynomial Matrix
namespace WeightedHilbert.Sylvester

variable {K : Type*} [Field K] {m n : ℕ} {f g : K[X]}

lemma small_multiple (hf : f.natDegree = m) {v : Fin m → K} (h : f ∣ vectorPoly v) :
    v = 0 := by
  apply vectorPoly_eq_zero
  by_contra hne
  have h₁ := natDegree_le_of_dvd h hne
  have h₂ := (natDegree_lt_iff_degree_lt hne).mpr (degree_vectorPoly v)
  exact (h₁.trans_lt h₂).ne hf

lemma trivial_kernel (hf : f.natDegree = m) (hg : g.natDegree = n)
    (hc : IsCoprime f g) {v : Fin (n+m) → K} (hv : sylvester f g m n *ᵥ v = 0) :
    v = 0 := by
  have he : combination f g m n v = 0 := by
    apply eq_combination hf hg (by rw [degree_lt_iff_coeff_zero]; simp)
    simpa using hv
  unfold combination at he
  have h₁ : g ∣ f * vectorPoly (first m n v) := by
    rw [eq_neg_of_add_eq_zero_left he]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have h₂ : f ∣ g * vectorPoly (last m n v) := by
    rw [eq_neg_of_add_eq_zero_right he]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have hL := small_multiple hg (hc.symm.dvd_of_dvd_mul_left h₁)
  have hR := small_multiple hf (hc.dvd_of_dvd_mul_left h₂)
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact congrFun hL j
  · exact congrFun hR j

lemma coprime_of_det_ne_zero (hf : f.natDegree = m) (hg : g.natDegree = n)
    (hm : 0 < m) (h : (sylvester f g m n).det ≠ 0) : IsCoprime f g := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu
    (fun i => (1:K[X]).coeff i.val)
  have hp : (1:K[X]).degree < ↑(n+m) := by
    rw [degree_one]
    exact_mod_cast (by omega : 0 < n+m)
  have he := eq_combination hf hg hp hv
  refine ⟨vectorPoly (first m n v),vectorPoly (last m n v),?_⟩
  rw [mul_comm _ f,mul_comm _ g]
  exact he

lemma resultant_zero_iff_not_coprime (hf : f.natDegree = m) (hg : g.natDegree = n)
    (hm : 0 < m) :
    Polynomial.resultant f g m n = 0 ↔ ¬ IsCoprime f g := by
  rw [Polynomial.resultant]
  refine ⟨fun h hc => ?_, fun hn => by_contra fun h =>
    hn (coprime_of_det_ne_zero hf hg hm h)⟩
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  exact hv (trivial_kernel hf hg hc he)

theorem resultant_zero_iff [IsAlgClosed K] (hf : f.natDegree = m) (hg : g.natDegree = n)
    (hm : 0 < m) :
    Polynomial.resultant f g m n = 0 ↔ ∃ z : K, f.eval z = 0 ∧ g.eval z = 0 := by
  rw [resultant_zero_iff_not_coprime hf hg hm,
    Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
  simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, not_forall, not_or, not_not]

theorem map_resultant_zero_iff {R : Type*} [CommRing R] (φ : R →+* ℂ) (f g : R[X]) {m n : ℕ}
    (hf : (f.map φ).natDegree = m) (hg : (g.map φ).natDegree = n) (hm : 0 < m) (_hn : 0 < n) :
    φ (Polynomial.resultant f g m n) = 0 ↔
      ∃ z : ℂ, (f.map φ).eval z = 0 ∧ (g.map φ).eval z = 0 := by
  rw [map_resultant, resultant_zero_iff hf hg hm]

theorem real_resultant_zero_iff (x : ℝ) (f g : Polynomial (Polynomial ℚ)) {m n : ℕ}
    (hf : (f.map (eval₂RingHom (algebraMap ℚ ℂ) (x:ℂ))).natDegree = m)
    (hg : (g.map (eval₂RingHom (algebraMap ℚ ℂ) (x:ℂ))).natDegree = n)
    (hm : 0 < m) (hn : 0 < n) :
    aeval x (Polynomial.resultant f g m n) = 0 ↔
      ∃ z : ℂ, (f.map (eval₂RingHom (algebraMap ℚ ℂ) (x:ℂ))).eval z = 0 ∧
        (g.map (eval₂RingHom (algebraMap ℚ ℂ) (x:ℂ))).eval z = 0 := by
  rw [← map_resultant_zero_iff _ _ _ hf hg hm hn]
  change aeval x _ = 0 ↔ aeval (algebraMap ℝ ℂ x) _ = 0
  rw [aeval_algebraMap_apply]
  exact ((map_eq_zero_iff _ (algebraMap ℝ ℂ).injective)).symm

end WeightedHilbert.Sylvester
