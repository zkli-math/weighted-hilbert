import WeightedHilbert.Exterior

/-!
# Changing the radii and scaling the coefficients

Nearest spacing estimates are equivalent to those with arbitrary
admissible radii. The unit-background estimate is the intermediate
statement in the insertion proof, equation (3.4).
-/
noncomputable section
open MeasureTheory ComplexConjugate
namespace WeightedHilbert

def UnitEstimate (a c : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (x b m : I → ℝ), Admissible x b →
    (∀ i, 0 ≤ m i) →
    energy x m 1 + a * exterior x b m - c * weight b m ≤ a * spanLength x b

variable {ι : Type} [Fintype ι] {x b : ι → ℝ}

theorem H_mul (x : ι → ℝ) (u : ι → ℂ) (z : ℂ) :
    H x (fun i => z * u i) = Complex.normSq z * H x u := by
  have h : cForm x (fun i => z * u i) = Complex.normSq z * cForm x u := by
    simp only [cForm, ← Complex.mul_conj, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  simp only [H, h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

omit [Fintype ι] in
theorem mass_mul (u : ι → ℂ) (z : ℂ) (i : ι) :
    mass (fun j => z * u j) i = Complex.normSq z * mass u i :=
  Complex.normSq_mul _ _

theorem W_mul (b : ι → ℝ) (u : ι → ℂ) (z : ℂ) :
    W b (fun i => z * u i) = Complex.normSq z * W b u := by
  simp only [W, weight, mass_mul, Finset.mul_sum, mul_div_assoc]

theorem exterior_mul (x b : ι → ℝ) (u : ι → ℂ) (z : ℂ) :
    exterior x b (mass (fun i => z * u i)) = Complex.normSq z * exterior x b (mass u) := by
  simp only [exterior, density, pole, mass_mul, mul_div_assoc, ← Finset.mul_sum,
    integral_const_mul]

theorem W_nonneg (hb : Admissible x b) (u : ι → ℂ) : 0 ≤ W b u :=
  Finset.sum_nonneg fun i _ => div_nonneg (mass_nonneg u i) (hb.pos i).le

omit [Fintype ι] in
theorem exists_mass_pos {u : ι → ℂ} (hu : u ≠ 0) : ∃ i, 0 < mass u i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  exact ⟨i, Complex.normSq_pos.mpr hi⟩

theorem W_pos (hb : Admissible x b) {u : ι → ℂ} (hu : u ≠ 0) : 0 < W b u := by
  obtain ⟨i, hi⟩ := exists_mass_pos hu
  exact Finset.sum_pos' (fun j _ => div_nonneg (mass_nonneg u j) (hb.pos j).le)
    ⟨i, Finset.mem_univ _, div_pos hi (hb.pos _)⟩

theorem Works.nonneg {c : ℝ} (hc : Works c) : 0 ≤ c := by
  let x : Bool → ℝ := fun i => if i then 1 else 0
  have h : Nearest x (fun _ => 1) := by
    refine ⟨⟨by simp, ?_⟩, ?_⟩
    · intro i j
      cases i <;> cases j <;> norm_num [x]
    · intro i
      exact ⟨!i, by cases i <;> decide, by cases i <;> norm_num [x]⟩
  have he := (abs_nonneg _).trans (hc x _ h (fun _ => 1))
  exact nonneg_of_mul_nonneg_left he
    (W_pos h.toAdmissible (by intro h'; simpa using congrFun h' true))

theorem admissible_exists_nearest [Nontrivial ι] (hb : Admissible x b) :
    ∃ r, Nearest x r ∧ ∀ i, b i ≤ r i := by
  classical
  have ne (i : ι) : (Finset.univ.erase i).Nonempty := by
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩
  let r := fun i => (Finset.univ.erase i).inf' (ne i) fun j => |x i - x j|
  have ge (i : ι) : b i ≤ r i := Finset.le_inf' _ _ fun j hj =>
    hb.sep i j (Finset.mem_erase.mp hj).1.symm
  refine ⟨r, ⟨⟨fun i => (hb.pos i).trans_le (ge i), ?_⟩, ?_⟩, ge⟩
  · intro i j hij
    exact Finset.inf'_le (fun j => |x i - x j|)
      (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩)
  · intro i
    obtain ⟨j,hj,h⟩ := Finset.exists_mem_eq_inf' (ne i) (fun j => |x i - x j|)
    exact ⟨j,(Finset.mem_erase.mp hj).1.symm,h.symm⟩

theorem works_iff_aux {c : ℝ} : Works c ↔ WorksAux c := by
  refine ⟨fun hc => ?_, fun hc _ _ x b h u => hc x b h.toAdmissible u⟩
  intro I inst x b hb u
  have hp := Works.nonneg hc
  rcases subsingleton_or_nontrivial I with h | h
  · have hz : cForm x u = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact Finset.sum_eq_zero fun j _ => by simp [Subsingleton.elim j i]
    simpa [H, hz] using (mul_nonneg hp (W_nonneg hb u))
  · obtain ⟨r,hr,hle⟩ := admissible_exists_nearest hb
    exact (hc x r hr u).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      (fun i _ => div_le_div_of_nonneg_left (mass_nonneg u i) (hb.pos i) (hle i))) hp)

end WeightedHilbert
