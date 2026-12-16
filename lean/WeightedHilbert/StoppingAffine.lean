import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import WeightedHilbert.StoppingKernels

/-! # Whole-line substitutions, with integrability in both directions -/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Stopping

lemma affine_integral {f g : ℝ → ℝ} (a : ℝ) {b : ℝ} (hb : b ≠ 0)
    (he : ∀ v, f (a + b*v) = g v) (hg : Integrable g) :
    Integrable f ∧ (∫ x, f x) = |b| * ∫ v, g v := by
  have heq : (fun v => f (a + b*v)) = g := funext he
  rw [← heq] at hg ⊢
  have hf := (integrable_comp_mul_left_iff (fun x => f (a+x)) hb).mp hg
  constructor
  · exact ((measurePreserving_add_left volume a).integrable_comp_emb (g := f)
      (MeasurableEquiv.addLeft a).measurableEmbedding).mp hf
  · have h := Measure.integral_comp_mul_left (fun x => f (a+x)) b
    rw [integral_add_left_eq_self, smul_eq_mul, abs_inv] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hb), one_mul]

lemma reflect_integral {f g : ℝ → ℝ} (he : ∀ x, f (-x) = g x) (hg : Integrable g) :
    Integrable f ∧ (∫ x, f x) = ∫ x, g x := by
  simpa using affine_integral (f := f) 0 (b := -1) (by norm_num)
    (fun v => by simpa using he v) hg

/-- Substitute x = z + b v and x = z - b v on the two sides of z.
The negative side may be truncated at a measurable subset of positive v. -/
lemma split_integral {f g h : ℝ → ℝ} {t : Set ℝ} (ht : MeasurableSet t)
    (ht' : t ⊆ Ioi 0) {z b : ℝ} (hb : 0 < b) (hz : f z = 0)
    (hg : IntegrableOn g (Ioi 0)) (hh : IntegrableOn h t)
    (hr : ∀ v, 0 < v → f (z + b*v) = g v)
    (hl : ∀ v, 0 < v → f (z - b*v) = t.indicator h v) :
    Integrable f ∧ (∫ x, f x) = b * ((∫ v in Ioi (0 : ℝ), g v) + ∫ v in t, h v) := by
  have hgi := (integrable_indicator_iff measurableSet_Ioi).mpr hg
  have hhi := (integrable_indicator_iff ht).mpr hh
  have hh' := reflect_integral (f := fun v => t.indicator h (-v))
    (fun v => by simp) hhi
  have he (v : ℝ) : f (z + b*v) = (Ioi 0).indicator g v + t.indicator h (-v) := by
    rcases lt_trichotomy v 0 with hv|rfl|hv
    · rw [indicator_of_notMem (show v ∉ Ioi 0 from not_lt.mpr hv.le), zero_add,
        show z+b*v=z-b*(-v) by ring]
      exact hl _ (neg_pos.mpr hv)
    · rw [mul_zero, add_zero, hz, neg_zero,
        indicator_of_notMem (show (0:ℝ) ∉ Ioi 0 by simp),
        indicator_of_notMem (show (0:ℝ) ∉ t from fun h => (lt_irrefl _ : ¬ (0:ℝ) < 0) (ht' h)),
        add_zero]
    · rw [indicator_of_mem (show v ∈ Ioi 0 from hv),
        indicator_of_notMem (show -v ∉ t from
          fun h => (not_lt.mpr (neg_nonpos.mpr hv.le)) (ht' h)), add_zero]
      exact hr _ hv
  obtain ⟨hi, hsum⟩ := affine_integral (f := f) z hb.ne' he (hgi.add hh'.1)
  refine ⟨hi, ?_⟩
  rw [abs_of_pos hb, integral_add hgi hh'.1, hh'.2, integral_indicator ht,
    integral_indicator measurableSet_Ioi] at hsum
  exact hsum

end WeightedHilbert.Stopping
