import WeightedHilbert.RateFinite

/-!
# Bounding the two parts of a list separately

For the purpose of induction put C₁ = 0. Auxiliary radii are
preserved when passing to sublists. A strict gain over the previous
optimum therefore requires a substantial term across every partition.
-/
noncomputable section
open Finset ComplexConjugate
open scoped Classical
namespace WeightedHilbert.FixedSize
open Rate
variable {n m : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {δ : ℝ}

lemma one_eq : finiteConstant 1 = 0 := by
  have he : ratiosOf 1 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨_,_,_,_,hb,_⟩
    obtain ⟨j,h,_⟩ := hb.attains 0
    exact h (Subsingleton.elim _ _)
  rw [finiteConstant,he,Real.sSup_empty]

lemma nonneg (hn : 1 ≤ n) : 0 ≤ finiteConstant n := by
  obtain rfl|h := eq_or_lt_of_le hn
  · exact one_eq.ge
  · exact finite_nonneg h

lemma small_bound {ι : Type} [Fintype ι] {x b : ι → ℝ} (hb : Admissible x b)
    (u : ι → ℂ) (hm : 1 ≤ m) (h : Fintype.card ι ≤ m) :
    ‖hilbertSum x u‖ ≤ finiteConstant m * W b u := by
  by_cases hu : u = 0
  · simp [hu,hilbertSum,W,weight,mass]
  rcases subsingleton_or_nontrivial ι with hi|hi
  · have he : hilbertSum x u = 0 :=
      sum_eq_zero (fun i _ => sum_eq_zero fun j _ => by simp [Subsingleton.elim j i])
    rw [he,norm_zero]
    exact mul_nonneg (nonneg hm) (W_nonneg hb u)
  have hw := W_pos hb hu
  obtain ⟨r,hr,he⟩ := padded hb hw
    ((Fintype.one_lt_card_iff_nontrivial.mpr hi).trans_le h) h
  exact (div_le_iff₀ hw).mp (he.trans (le_csSup (bounded_ratios m) hr))

def term (x : Fin n → ℝ) (u : Fin n → ℂ) (i j : Fin n) :=
  conj (u i) * u j / ((x i-x j : ℝ) : ℂ)

def pairPart (x : Fin n → ℝ) (u : Fin n → ℂ) (s t : Finset (Fin n)) :=
  ∑ i ∈ s, ∑ j ∈ t, term x u i j

lemma part_bound (hb : Admissible x b) (u : Fin n → ℂ)
    (s : Finset (Fin n)) (hm : 1 ≤ m) (h : s.card ≤ m) :
    ‖pairPart x u s s‖ ≤ finiteConstant m * ∑ i ∈ s, mass u i/b i := by
  have hs : Admissible (fun i : s => x i.val) (fun i => b i.val) :=
    ⟨fun i => hb.pos _,fun i j he => hb.sep _ _ (fun eq => he (Subtype.ext eq))⟩
  have he := small_bound hs (fun i => u i.val) hm (by simpa using h)
  have ht (i) : (∑ j ∈ s, term x u i j) = ∑ j : s, term x u i j.val :=
    sum_subtype s (fun _ => Iff.rfl) _
  unfold pairPart
  simp_rw [ht]
  rw [sum_subtype s (fun _ => Iff.rfl),sum_subtype s (fun _ => Iff.rfl) (fun i => mass u i / b i)]
  exact he

lemma pair_sum (x : Fin n → ℝ) (u : Fin n → ℂ) (s : Finset (Fin n)) :
    hilbertSum x u = pairPart x u s s + pairPart x u s sᶜ +
      (pairPart x u sᶜ s + pairPart x u sᶜ sᶜ) := by
  unfold pairPart
  rw [← sum_add_distrib,← sum_add_distrib]
  simp_rw [sum_add_sum_compl]
  rfl

lemma cross_bound {s t : Finset (Fin n)} (hδ : 0 ≤ δ)
    (h : ∀ i ∈ s, ∀ j ∈ t, ‖term x u i j‖ ≤ δ) :
    ‖pairPart x u s t‖ ≤ n^2 * δ := by
  have ha : (s.card:ℝ) ≤ n := by exact_mod_cast (show s.card ≤ n by simpa using card_le_univ s)
  have hb : (t.card:ℝ) ≤ n := by exact_mod_cast (show t.card ≤ n by simpa using card_le_univ t)
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi =>
    (norm_sum_le _ _).trans (sum_le_sum (fun j hj => h i hi j hj))).trans ?_)
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul ha hb (by positivity) (by positivity)) hδ

lemma across (hb : Admissible x b) (hn : 2 ≤ n) (hδ : 0 < δ)
    (hs : finiteConstant (n-1) * W b u + 2*n^2*δ < ‖hilbertSum x u‖)
    (s : Finset (Fin n)) (hs₀ : 0 < s.card) (hs₁ : s.card < n) :
    ∃ i ∈ s, ∃ j ∉ s, δ < ‖term x u i j‖ := by
  by_contra! h
  apply hs.not_ge
  have hc : sᶜ.card ≤ n-1 := by rw [card_compl,Fintype.card_fin]; omega
  have h₁ := part_bound hb u s (show 1 ≤ n-1 by omega) (by omega)
  have h₂ := part_bound hb u sᶜ (show 1 ≤ n-1 by omega) hc
  have h₃ : ‖pairPart x u s sᶜ‖ ≤ n^2 * δ :=
    cross_bound hδ.le (fun i hi j hj => h i hi j (mem_compl.mp hj))
  have h₄ : ‖pairPart x u sᶜ s‖ ≤ n^2 * δ := by
    apply cross_bound hδ.le
    intro i hi j hj
    have h' := h j hj i (mem_compl.mp hi)
    simp only [term,norm_div,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs] at h' ⊢
    rwa [mul_comm,abs_sub_comm]
  rw [pair_sum x u s]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  rw [W,weight,← sum_add_sum_compl s (fun i => mass u i/b i)]
  linarith only [h₁,h₂,h₃,h₄]

end WeightedHilbert.FixedSize
