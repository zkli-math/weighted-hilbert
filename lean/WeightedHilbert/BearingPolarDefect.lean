import WeightedHilbert.BearingPolarSelect

/-!
# The signed deficit as a quadratic form

The parallelogram law bounds the defect after changing coefficients.
We polarize the original vector against a maximizer whose moduli
agree with the original ones on the selected blocks.
-/
noncomputable section
open Finset ComplexConjugate
namespace WeightedHilbert.Bearing.Polar
open Profile

variable {n : ℕ} {x b : Fin n → ℝ} {u v : Fin n → ℂ} {a μ : ℝ}

lemma form_parallelogram (x : Fin n → ℝ) (u v : Fin n → ℂ) :
    H x (u+v) + H x (u-v) = 2 * (H x u + H x v) := by
  have he : cForm x (u+v) + cForm x (u-v) =
      cForm x u + cForm x u + (cForm x v + cForm x v) := by
    unfold cForm
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply,Pi.sub_apply,map_add,map_sub]
    ring
  unfold H
  rw [← Complex.add_re,he]
  simp only [Complex.add_re]
  ring

lemma weight_parallelogram (b : Fin n → ℝ) (u v : Fin n → ℂ) :
    W b (u+v) + W b (u-v) = 2 * (W b u + W b v) := by
  unfold W weight
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [mass,Pi.add_apply,Pi.sub_apply,Complex.normSq_add,Complex.normSq_sub]
  ring

lemma parallelogram (x b : Fin n → ℝ) (μ : ℝ) (u v : Fin n → ℂ) :
    defect x b (u+v) μ + defect x b (u-v) μ = 2 * (defect x b u μ + defect x b v μ) := by
  unfold defect
  linarith only [form_parallelogram x u v,congrArg (μ * ·) (weight_parallelogram b u v)]

def blend (u v : Fin n → ℂ) (ζ : ℂ) := u + fun i => ζ * v i

lemma rotated (x b : Fin n → ℝ) (μ : ℝ) (v : Fin n → ℂ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    defect x b (fun i => ζ * v i) μ = defect x b v μ := by
  rw [defect,defect,W_mul,H_mul,Complex.normSq_eq_norm_sq,hζ,one_pow,one_mul,one_mul]

lemma max_le (b : Fin n → ℝ) (μ : ℝ) (hm : mass v = mass u) (hv : IsPhaseMax x 0 v) :
    defect x b v μ ≤ defect x b u μ := by
  have h := hv u hm.symm
  simp only [phase,mul_zero,zero_mul,add_zero] at h
  rw [defect,defect,W,W,hm]
  exact sub_le_sub_left h _

/-- The original coefficients and their replacement need agree in
modulus only on the retained blocks. -/
structure Partner (x b : Fin n → ℝ) (μ : ℝ) (u v : Fin n → ℂ) : Prop where
  same : mass v = mass (cut u (retained x b u))
  max : IsPhaseMax x 0 v
  cost : defect x b v μ ≤ 10^27 * defect x b u μ

lemma Partner.selected (p : Partner x b μ u v) : Selected x b v (retained x b u) :=
  same_selected (cut_selected x b u) p.same

lemma Partner.weights (p : Partner x b μ u v) {B : Block b} (hB : B ∈ retained x b u) :
    B.weights v = B.weights u :=
  (same_weights p.same B).trans (cut_weight hB u)

lemma Partner.total (p : Partner x b μ u v) {B : Block b} (hB : B ∈ retained x b u) :
    weightB v B = weightB u B := by rw [weightB,weightB,p.weights hB]

lemma Partner.norm (p : Partner x b μ u v) {B : Block b} (hB : B ∈ retained x b u)
    (i : Fin B.len) : ‖v (B.site i)‖ = ‖u (B.site i)‖ := by
  rw [same_norm p.same,cut_at hB]

namespace Setup
variable (h : Setup x b a μ)
include h

lemma add_le (u v : Fin n → ℂ) :
    defect x b (u+v) μ ≤ 2 * (defect x b u μ + defect x b v μ) := by
  rw [← parallelogram]
  exact le_add_of_nonneg_right (h.defect_nn _)

lemma exists_partner (u : Fin n → ℂ) : ∃ v, Partner x b μ u v := by
  let w := cut u (retained x b u)
  obtain ⟨v,hm,hv⟩ := phaseMaximum x (mass w) (mass_nonneg w) 0
  refine ⟨v,hm,hv,(max_le b μ hm hv).trans ?_⟩
  have h₁ := h.add_le (w-u) u
  rw [sub_add_cancel] at h₁
  have h₂ : W b (w-u) ≤ 10^25 * defect x b u μ := h.cut_error u
  linarith only [h₁,h₂,h.defect_upper (w-u),h.defect_nn u]

lemma blend_le (p : Partner x b μ u v) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    defect x b (blend u v ζ) μ ≤ 10^28 * defect x b u μ := by
  refine (h.add_le u (fun i => ζ * v i)).trans ?_
  rw [rotated x b μ v hζ]
  linarith only [p.cost,h.defect_nn u]

lemma blend_shape (p : Partner x b μ u v) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Profile.distance x b (blend u v ζ) a ≤ 10^46 * defect x b u μ := by
  refine (h.shape _).trans ?_
  linarith only [h.blend_le p hζ]

end Setup
end WeightedHilbert.Bearing.Polar
