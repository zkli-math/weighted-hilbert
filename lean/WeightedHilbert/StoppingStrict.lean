import WeightedHilbert.StoppingFormula

/-!
# The strict entropy estimate

For finitely many visits the probability of passing every point
is strictly positive at almost every location. This leaves a positive
error in the logarithm inequality whenever at least one mass is positive.
-/
noncomputable section
open MeasureTheory Filter
namespace WeightedHilbert.Stopping

variable {n : ℕ} {x b p q m : Fin n → ℝ} {r l : Fin n → Ray}

/-- Keep the term discarded in the non-strict entropy estimate. -/
lemma entropy_lt_cost (d c : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hpos : ∃ i, 0 < d i) (hc : (∑ i, Real.exp (-c i)) < 1) :
    phi (∑ i, d i) - ∑ i, phi (d i) < ∑ i, d i * c i := by
  have hdS (i : Fin n) : d i ≤ ∑ j, d j :=
    Finset.single_le_sum (f := d) (fun j _ => hd j) (Finset.mem_univ i)
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => entropy_term (hd i) (hdS i) (c i))
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum] at h
  obtain ⟨i,hi⟩ := hpos
  have hh := mul_lt_mul_of_pos_left hc (hi.trans_le (hdS i))
  change (∑ i, d i) * Real.log (∑ i, d i) - ∑ i, phi (d i) < _
  linarith only [h,hh]

theorem strict_schur (hx : StrictMono x) (hb : ∀ i, 0 < b i)
    (hr : ∀ i, Good (r i) (p i)) (hl : ∀ i, Good (l i) (q i))
    (hm : ∀ i, 0 ≤ m i) (hpos : ∃ i, 0 < m i) (hE : Integrable (entropy x m 0)) :
    2 * Real.pi * energy x m 0 <
      ∑ i, m i * ∫ y : ℝ, siteCharge x b r l p q i y / (y - x i)^2 := by
  let C := siteCharge x b r l p q
  let f := fun i y => m i * (C i y / (y-x i)^2)
  have hf (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (f i) :=
    (cost_integral hx hb hr hl i).1.const_mul (m i)
  have hbound : ∀ᵐ y : ℝ, entropy x m 0 y < ∑ i, f i y := by
    filter_upwards [ae_distinct hx.injective] with y hy
    have hprob := total_probability Finset.univ _
      (fun i => exponent (r i) (l i) (p i) (q i) (x i) (b i) y) hy.1
      (fun i => exponent_pos (hr i) (hl i) (hb i) (hy.2 i))
    have hc : (∑ i, Real.exp (-C i y)) < 1 :=
      (lt_add_of_pos_right _ (Real.exp_pos _)).trans_eq hprob
    have hp (i : Fin n) : 0 ≤ pole x m i y := div_nonneg (hm i) (sq_nonneg _)
    obtain ⟨i,hi⟩ := hpos
    have hi' : 0 < pole x m i y := div_pos hi (sq_pos_of_ne_zero (sub_ne_zero.mpr (hy.2 i)))
    unfold entropy
    rw [zero_add,show phi 0 = 0 by simp [phi],sub_zero]
    refine (entropy_lt_cost (fun j => pole x m j y) (fun j => C j y) hp ⟨i,hi'⟩ hc).trans_eq ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold f pole
    ring
  have hle : entropy x m 0 ≤ᶠ[ae volume] (fun y => ∑ i, f i y) :=
    hbound.mono fun _ h => h.le
  have hi := integrable_finset_sum Finset.univ hf
  have h := lt_of_le_of_ne (integral_mono_ae hE hi hle) (by
    intro he
    have heq := (integral_eq_iff_of_ae_le hE hi hle).mp he
    obtain ⟨y,hy,he'⟩ := (hbound.and heq).exists
    exact hy.ne he')
  rw [integral_finset_sum Finset.univ hf] at h
  rw [energy,mul_div_cancel₀ _ (show (2:ℝ)*Real.pi ≠ 0 by positivity)]
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  exact integral_const_mul (m i) (fun y => C i y / (y-x i)^2)

end WeightedHilbert.Stopping
