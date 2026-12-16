import WeightedHilbert.Scaling

/-!
# The final step of the insertion argument

We can optimize the size and the phase of a copy at the same time.
The needed assertion is the discriminant test for a quadratic in one
complex scalar. In particular we get the positivity of the common
parameter without any assumption on the sign of the error term.
-/
noncomputable section
open MeasureTheory ComplexConjugate
namespace WeightedHilbert

/-- Completing the square, including the two degenerate cases. -/
theorem discriminant {S : ℂ} {B D : ℝ}
    (h : ∀ z : ℂ, 2 * (z * S).re ≤ B + Complex.normSq z * D) :
    0 ≤ D ∧ Complex.normSq S ≤ B * D := by
  have hB : 0 ≤ B := by simpa using h 0
  have hD : 0 ≤ D := by
    by_contra! hn
    let t := Real.sqrt ((B+1)/(-D))
    have hsq : t * t * D = -(B+1) := by
      rw [← sq, show t ^ 2 = (B+1)/(-D) from
        Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
      field_simp [hn.ne]
    have hp := h (t : ℂ)
    have hm := h (-(t : ℂ))
    rw [neg_mul, Complex.neg_re, Complex.normSq_neg] at hm
    rw [Complex.normSq_ofReal, hsq] at hp hm
    linarith
  refine ⟨hD, ?_⟩
  rcases hD.eq_or_lt with he | hD
  · by_cases hs : S = 0
    · simp [hs, ← he]
    have hz := h (((B+1 : ℝ) : ℂ) / S)
    rw [div_mul_cancel₀ _ hs, Complex.ofReal_re, ← he, mul_zero, add_zero] at hz
    linarith
  · have hz := h (conj S / (D : ℂ))
    rw [div_mul_eq_mul_div, mul_comm (conj S), Complex.mul_conj,
      Complex.div_ofReal_re, Complex.ofReal_re, Complex.normSq_div,
      Complex.normSq_conj, Complex.normSq_ofReal] at hz
    field_simp at hz
    linarith

variable {ι : Type} [Fintype ι] {a c : ℝ} {x b : ι → ℝ}

theorem UnitEstimate.consequence (h : UnitEstimate a c)
    (hid : PhaseIdentity) (hmax : PhaseMaximum) (hb : Admissible x b) (u : ι → ℂ) :
    0 ≤ c * W b u - H x u - a * exterior x b (mass u) ∧
    Complex.normSq (∑ i, u i) ≤
      (a * spanLength x b) * (c * W b u - H x u - a * exterior x b (mass u)) := by
  apply discriminant
  intro z
  have hi := h x b _ hb (mass_nonneg (fun i => z * u i))
  have he := phase_le_energy hid hmax hb.injective (fun i => z * u i) (r := 1) zero_le_one
  change energy _ _ 1 + a * exterior _ _ _ - c * W _ _ ≤ _ at hi
  rw [W_mul, exterior_mul] at hi
  rw [phase, H_mul, ← Finset.mul_sum, one_pow] at he
  linarith

theorem UnitEstimate.positive (h : UnitEstimate a c)
    (hid : PhaseIdentity) (hmax : PhaseMaximum) (ha : 0 ≤ a) : 0 < a := by
  by_contra! hneg
  have ha0 := le_antisymm hneg ha
  have hu : Admissible (fun _ : Unit => 0) (fun _ => 1) := ⟨by simp, by simp⟩
  have h1 := (h.consequence hid hmax hu (fun _ => 1)).2
  norm_num [ha0] at h1

theorem UnitEstimate.one_sided (h : UnitEstimate a c)
    (hid : PhaseIdentity) (hmax : PhaseMaximum) (ha : 0 ≤ a)
    (hb : Admissible x b) (u : ι → ℂ) :
    H x u + a * exterior x b (mass u) +
      Complex.normSq (∑ i, u i) / (a * spanLength x b) ≤ c * W b u := by
  obtain ⟨hn,hq⟩ := h.consequence hid hmax hb u
  rcases (mul_nonneg ha (show 0 ≤ spanLength x b from ENNReal.toReal_nonneg)).eq_or_lt
    with he | hp
  · rw [← he, div_zero]
    linarith
  · have hdiv := (div_le_iff₀ hp).mpr (by rw [mul_comm]; exact hq :
        Complex.normSq (∑ i, u i) ≤
          (c * W b u - H x u - a * exterior x b (mass u)) * (a * spanLength x b))
    linarith

theorem UnitEstimate.strong (h : UnitEstimate a c)
    (hid : PhaseIdentity) (hmax : PhaseMaximum) (ha : 0 ≤ a) : Strong a c := by
  intro I inst x b hb u
  rcases le_total 0 (H x u) with hpos|hneg
  · rw [abs_of_nonneg hpos]
    exact h.one_sided hid hmax ha hb u
  · rw [abs_of_nonpos hneg]
    have he := h.one_sided hid hmax ha hb (fun i => conj (u i))
    simpa only [H_conj, W, mass_conj, ← map_sum, Complex.normSq_conj] using he

theorem Strong.strict (h : Strong a c) (ha : 0 < a)
    (hb : Admissible x b) {u : ι → ℂ} (hu : u ≠ 0) : |H x u| < c * W b u := by
  have hV := exterior_pos hb (mass_nonneg u) (exists_mass_pos hu)
  have hq := div_nonneg (Complex.normSq_nonneg (∑ i, u i))
    (mul_nonneg ha.le (show 0 ≤ spanLength x b from ENNReal.toReal_nonneg))
  linarith [h x b hb u, mul_pos ha hV]

end WeightedHilbert
