import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.FieldTheory.AlgebraicClosure
import WeightedHilbert.AlgebraicEigen

/-!
# A criterion for algebraicity over the rationals

Work in the ambient complex numbers, with the algebraic numbers as the
scalar field. A nonzero finite-dimensional subspace stable under
multiplication by x forces x itself to be algebraic.
-/
noncomputable section
namespace WeightedHilbert.Algebraic

abbrev K := algebraicClosure ℚ ℂ

lemma scalar_mul_mem {W : Submodule K ℂ} {x z : ℂ} (hx : x ∈ K) (hz : z ∈ W) :
    x*z ∈ W :=
  W.smul_mem (⟨x,hx⟩ : K) hz

lemma stable_span {S : Set ℂ} {x : ℂ} (hf : S.Finite) (hn : ∃ z ∈ S, z ≠ 0)
    (hs : ∀ z ∈ S, x*z ∈ Submodule.span K S) : x ∈ K := by
  let W := Submodule.span K S
  have hw : W ≠ ⊥ := by
    obtain ⟨z,hz,hz'⟩ := hn
    have h : z ∈ W := Submodule.subset_span hz
    intro he
    rw [he, Submodule.mem_bot] at h
    exact hz' h
  have ht : ∀ z ∈ W, x • z ∈ W := by
    intro z hz
    change x*z ∈ W
    induction hz using Submodule.span_induction with
    | mem z h => exact hs z h
    | zero => simp
    | add u v _ _ hu hv => rw [mul_add]; exact W.add_mem hu hv
    | smul a z _ h => rw [mul_smul_comm]; exact W.smul_mem _ h
  have hi : IsIntegral K x := isIntegral_of_smul_mem_submodule W hw (Submodule.fg_span hf) x ht
  exact mem_algebraicClosure_iff'.mpr (isIntegral_trans x hi)

lemma ofReal_alg {x : ℝ} (h : (x:ℂ) ∈ K) : IsAlgebraic ℚ x := by
  apply (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mp
  exact mem_algebraicClosure_iff.mp h

lemma endWeight_mem {n : ℕ} (i : Fin n) : (endWeight n i : ℂ) ∈ K := by
  simp only [endWeight, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_natCast, Complex.ofReal_sub]
  exact K.add_mem (K.div_mem K.one_mem (K.add_mem (K.natCast_mem _) K.one_mem))
    (K.div_mem K.one_mem (K.sub_mem (K.natCast_mem _) (K.natCast_mem _)))

lemma grid_mem {n : ℕ} (i : Fin n) : (grid n i : ℂ) ∈ K := by
  simp only [grid, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast]
  exact K.add_mem (K.natCast_mem _) K.one_mem

lemma entry_mem {n : ℕ} (i j : Fin n) : entry n i j ∈ K := by
  rw [entry, Complex.ofReal_sub]
  exact K.div_mem (mem_algebraicClosure_iff'.mpr Complex.isIntegral_rat_I)
    (K.sub_mem (grid_mem _) (grid_mem _))

/-- The unscaled diagonal entries have no common value at the two lengths. -/
private lemma unequal :
    ∀ i : Fin 42, ∀ j : Fin 43,
      43 * ((j.val+1)*(43-j.val)) ≠ 44 * ((i.val+1)*(42-i.val)) := by
  decide +kernel

lemma endWeight_ne (i : Fin 42) (j : Fin 43) :
    (endWeight 42 i : ℂ) ≠ endWeight 43 j := by
  rw [Ne, Complex.ofReal_inj]
  have hi : (i.val:ℝ) < 42 := by exact_mod_cast i.isLt
  have hj : (j.val:ℝ) < 43 := by exact_mod_cast j.isLt
  have hi' := sub_pos.mpr hi
  have hj' := sub_pos.mpr hj
  have h := unequal i j
  have h' : (43:ℝ) * ((j.val+1)*(43-j.val)) ≠ 44 * ((i.val+1)*(42-i.val)) := by
    have he := (Nat.cast_injective (R := ℝ)).ne h
    simpa only [Nat.cast_mul, Nat.cast_sub i.isLt.le, Nat.cast_sub j.isLt.le,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using he
  intro he
  apply h'
  unfold endWeight at he
  push_cast at he
  field_simp at he
  linarith only [he]

end WeightedHilbert.Algebraic
