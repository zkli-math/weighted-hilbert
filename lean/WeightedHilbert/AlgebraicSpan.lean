import WeightedHilbert.AlgebraicField

/-!
# Algebraicity at a common eigenvalue

For eigenvectors u,v at a common eigenvalue the products uᵢvⱼ and
a uᵢvⱼ span a nonzero space over the algebraic numbers. Subtracting
the equations for i and j shows it is stable under multiplication by a.
-/
noncomputable section
open Matrix
namespace WeightedHilbert.Algebraic

variable {n m : ℕ} {a μ : ℂ} {u : Fin n → ℂ} {v : Fin m → ℂ}

def action (u : Fin n → ℂ) (i : Fin n) : ℂ :=
  ∑ j, entry n i j * u j

def mean (u : Fin n → ℂ) : ℂ := (∑ j, u j) / ((n:ℂ)+1)

def Equation (a μ : ℂ) (u : Fin n → ℂ) : Prop :=
  ∀ i, μ * u i = a * (endWeight n i : ℂ) * u i + action u i + mean u / a

lemma equation_of_kernel {a μ : ℝ} (h : residual n a μ *ᵥ u = 0) :
    Equation a μ u := by
  intro i
  have hi := congrFun h i
  rw [residual_apply, Pi.zero_apply] at hi
  rw [action, mean, div_div, mul_comm ((n:ℂ)+1)]
  linear_combination hi

lemma equation_at_curve (hn : 0 < n) {a μ : ℝ} (he : curve n a = μ) :
    ∃ u : Fin n → ℂ, u ≠ 0 ∧ Equation a μ u := by
  obtain ⟨u,hu,h⟩ := curve_kernel hn a
  rw [he] at h
  exact ⟨u,hu,equation_of_kernel h⟩

lemma Equation.scaled (h : Equation a μ u) (ha : a ≠ 0) (i : Fin n) :
    a * (μ * u i) = a^2 * (endWeight n i:ℂ) * u i + a * action u i + mean u := by
  rw [h i, mul_add, mul_add, mul_div_cancel₀ _ ha]
  ring

lemma eliminate (hu : Equation a μ u) (hv : Equation a μ v) (ha : a ≠ 0)
    (i : Fin n) (j : Fin m) :
    ((endWeight n i:ℂ)-endWeight m j) * (a * (a * (u i*v j))) =
      (action v j * (a*u i) - action u i * (a*v j)) + (mean v * u i - mean u * v j) := by
  linear_combination u i * hv.scaled ha j - v j * hu.scaled ha i

lemma action_mul_mem {W : Submodule K ℂ} {t : ℂ}
    (h : ∀ i, u i * t ∈ W) (i : Fin n) : action u i * t ∈ W := by
  rw [action, Finset.sum_mul]
  apply W.sum_mem
  intro j _
  rw [mul_assoc]
  exact scalar_mul_mem (entry_mem _ _) (h j)

lemma mean_mul_mem {W : Submodule K ℂ} {t : ℂ}
    (h : ∀ i, u i * t ∈ W) : mean u * t ∈ W := by
  rw [mean, div_eq_inv_mul, mul_assoc, Finset.sum_mul]
  exact scalar_mul_mem (K.inv_mem (K.add_mem (K.natCast_mem _) K.one_mem))
    (W.sum_mem fun i _ => h i)

lemma twice_mem {W : Submodule K ℂ}
    (hu : Equation a μ u) (hv : Equation a μ v) (ha : a ≠ 0)
    (hne : ∀ i j, (endWeight n i:ℂ) ≠ endWeight m j)
    (hz : ∀ i j, u i*v j ∈ W) (hw : ∀ i j, a*(u i*v j) ∈ W)
    (i : Fin n) (j : Fin m) : a * (a * (u i*v j)) ∈ W := by
  have h₁ (k : Fin m) : v k * (a*u i) ∈ W := by
    rw [show v k * (a*u i) = a*(u i*v k) by ring]
    exact hw i k
  have h₂ (k : Fin n) : u k * (a*v j) ∈ W := by
    rw [mul_left_comm]
    exact hw k j
  have h₃ (k : Fin m) : v k * u i ∈ W := by rw [mul_comm]; exact hz i k
  have h₄ (k : Fin n) : u k * v j ∈ W := hz k j
  have h₅ := W.add_mem (W.sub_mem (action_mul_mem h₁ j) (action_mul_mem h₂ i))
    (W.sub_mem (mean_mul_mem h₃) (mean_mul_mem h₄))
  rw [← eliminate hu hv ha] at h₅
  have h₆ := scalar_mul_mem
    (K.inv_mem (K.sub_mem (endWeight_mem i) (endWeight_mem j))) h₅
  rwa [inv_mul_cancel_left₀ (sub_ne_zero.mpr (hne i j))] at h₆

lemma parameter_mem (hu : Equation a μ u) (hv : Equation a μ v) (ha : a ≠ 0)
    (hne : ∀ i j, (endWeight n i:ℂ) ≠ endWeight m j)
    (hu' : u ≠ 0) (hv' : v ≠ 0) : a ∈ K := by
  let f : Fin n × Fin m → ℂ := fun p => u p.1 * v p.2
  let g : Fin n × Fin m → ℂ := fun p => a * f p
  let S := Set.range f ∪ Set.range g
  have hf : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hn : ∃ z ∈ S, z ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hu'
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv'
    exact ⟨f (i,j), Or.inl ⟨(i,j),rfl⟩, mul_ne_zero hi hj⟩
  let W := Submodule.span K S
  have hz (i : Fin n) (j : Fin m) : u i*v j ∈ W :=
    Submodule.subset_span (show u i*v j ∈ S from Or.inl ⟨(i,j),rfl⟩)
  have hw (i : Fin n) (j : Fin m) : a*(u i*v j) ∈ W :=
    Submodule.subset_span (show a*(u i*v j) ∈ S from Or.inr ⟨(i,j),rfl⟩)
  apply stable_span hf hn
  rintro _ (⟨⟨i,j⟩,rfl⟩|⟨⟨i,j⟩,rfl⟩)
  · exact hw i j
  · exact twice_mem hu hv ha hne hz hw i j

lemma eigenvalue_mem (hu : Equation a μ u) (ha : a ∈ K) (hu' : u ≠ 0) : μ ∈ K := by
  let W := Submodule.span K (Set.range u)
  have h (i : Fin n) : u i ∈ W := Submodule.subset_span (Set.mem_range_self i)
  have h' (i : Fin n) : u i * 1 ∈ W := by rw [mul_one]; exact h i
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu'
  apply stable_span (Set.finite_range u) ⟨u i,Set.mem_range_self i,hi⟩
  rintro _ ⟨j,rfl⟩
  have he := action_mul_mem h' j
  have hm := mean_mul_mem h'
  rw [mul_one] at he hm
  rw [hu j, div_eq_inv_mul]
  exact W.add_mem (W.add_mem (scalar_mul_mem (K.mul_mem ha (endWeight_mem j)) (h j)) he)
    (scalar_mul_mem (K.inv_mem ha) hm)

end WeightedHilbert.Algebraic
