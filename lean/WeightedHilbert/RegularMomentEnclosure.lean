import WeightedHilbert.RegularMomentSingular

/-!
# Rigorous moment enclosures

At a fixed visiting order the value and slope at the midpoint are enough,
together with lower and upper bounds for the second derivative.
-/
noncomputable section
open Set MeasureTheory
namespace WeightedHilbert.RegularMoment

def formula (small dest : Bool) (l r u d b : ℝ) :=
  singularMoment small dest l r + smoothMoment dest l r u d b

def estimate (small dest : Bool) (l r u d b v : ℝ) :=
  hat dest l r v * (singular small v + tangent (center l r) u d b v)

variable {l r : ℝ}

theorem estimate_integral (small dest : Bool) (hl : 0 ≤ l) (hlr : l < r) (u d b : ℝ) :
    IntegrableOn (estimate small dest l r u d b) (Ioo l r) ∧
    (∫ v in Ioo l r, estimate small dest l r u d b v) = formula small dest l r u d b := by
  have hs := hat_singular_int small dest hlr
  have ht := hat_poly_int dest l r u d b
  unfold estimate
  simp only [mul_add]
  refine ⟨Integrable.add hs ht, ?_⟩
  rw [integral_add hs ht, hat_singular small dest hl hlr, hat_poly dest hlr]
  rfl

variable {n s : ℕ} {m : Fin n → ℝ}

def chart (m : Fin n → ℝ) (i : Fin n) (s : ℕ) (small : Bool) (v : ℝ) :=
  smooth small v (m i) (base m i s v)

def chartSlope (m : Fin n → ℝ) (i : Fin n) (s : ℕ) (small : Bool) (v : ℝ) :=
  slope small v (m i) (base m i s v) (baseSlope m i s v)

def chartSecond (m : Fin n → ℝ) (i : Fin n) (s : ℕ) (small : Bool) (v : ℝ) :=
  second small v (m i) (base m i s v) (baseSlope m i s v) (baseSecond m i s v)

def moment (dest : Bool) (m : Fin n → ℝ) (i : Fin n) (l r : ℝ) :=
  if dest then right m i l r else left m i l r

theorem moment_eq (dest : Bool) (m : Fin n → ℝ) (i : Fin n) (l r : ℝ) :
    moment dest m i l r = ∫ v in Ioo l r, hat dest l r v * Regular.K m i v := by
  cases dest <;> rfl

theorem center_mem (hlr : l < r) : center l r ∈ Ioo l r := by
  unfold center
  constructor <;> linarith

/-- The moment comparison uses no smoothness across a cell endpoint. -/
theorem enclose (hc : Cell n s l r) (hm : ∀ j, 0 < m j) (i : Fin n) (small dest : Bool)
    {lo hi : ℝ} (hB : ∀ x ∈ Ioo l r,
      chartSecond m i s small x ∈ Icc lo hi) :
    moment dest m i l r ∈ Icc
      (formula small dest l r (chart m i s small (center l r))
        (chartSlope m i s small (center l r)) lo)
      (formula small dest l r (chart m i s small (center l r))
        (chartSlope m i s small (center l r)) hi) := by
  let u := chart m i s small (center l r)
  let d := chartSlope m i s small (center l r)
  have df (x : ℝ) (hx : x ∈ Ioo l r) :
      HasDerivAt (chart m i s small) (chartSlope m i s small x) x :=
    smooth_deriv small (hc.order hx).1 (hm i) (base_pos hm i _ _) (base_deriv m i (hc.order hx))
  have dd (x : ℝ) (hx : x ∈ Ioo l r) :
      HasDerivAt (chartSlope m i s small) (chartSecond m i s small x) x :=
    slope_derivative small (hc.order hx).1 (hm i) (base_pos hm i _ _)
      (base_deriv m i (hc.order hx)) (slope_deriv m i (hc.order hx))
  have hz := center_mem hc.lt
  have h₁ (x : ℝ) (hx : x ∈ Ioo l r) :
      estimate small dest l r u d lo x ≤ hat dest l r x * Regular.K m i x := by
    rw [K_split hm i (hc.order hx) small]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (tangent_lower df dd (fun v hv => (hB v hv).1) hz hx) _)
      (hat_nonneg hx dest)
  have h₂ (x : ℝ) (hx : x ∈ Ioo l r) :
      hat dest l r x * Regular.K m i x ≤ estimate small dest l r u d hi x := by
    rw [K_split hm i (hc.order hx) small]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (tangent_upper df dd (fun v hv => (hB v hv).2) hz hx) _)
      (hat_nonneg hx dest)
  obtain ⟨i₁,e₁⟩ := estimate_integral small dest hc.nonneg hc.lt u d lo
  obtain ⟨i₂,e₂⟩ := estimate_integral small dest hc.nonneg hc.lt u d hi
  have hmeas := (hat_cont dest l r).measurable.mul (Regular.measurable_K m i)
  have hiK : IntegrableOn (fun v => hat dest l r v * Regular.K m i v) (Ioo l r) := by
    refine Integrable.mono' i₂ hmeas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun v hv => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hat_nonneg hv dest)
      (Regular.K_pos hm i (hc.order hv).1).le)]
    exact h₂ v hv
  rw [moment_eq]
  exact ⟨e₁.symm.trans_le (setIntegral_mono_on i₁ hiK measurableSet_Ioo h₁),
    (setIntegral_mono_on hiK i₂ measurableSet_Ioo h₂).trans_eq e₂⟩

end WeightedHilbert.RegularMoment
