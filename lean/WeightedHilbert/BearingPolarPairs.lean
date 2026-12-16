import WeightedHilbert.BearingPolarScalar

/-!
# Polarization on a block

Measure the original coefficients against the maximizing partner.
The three profile errors pay for the variation of the relative phase.
No lower bound on the modulus of a sum of the two inputs is needed.
-/
noncomputable section
open Finset ComplexConjugate
namespace WeightedHilbert.Bearing.Polar
open Profile

variable {n : ℕ} {x b : Fin n → ℝ} {u v : Fin n → ℂ} {a μ : ℝ}
    {B : Block b} {ζ : ℂ}

def reading (u v : Fin n → ℂ) (ζ : ℂ) (j : Fin n) :=
  test (unit (u j)) (unit (v j)) ζ

lemma blend_weight {j : Fin n} (hn : ‖v j‖ = ‖u j‖) (b : Fin n → ℝ) (ζ : ℂ) :
    Profile.sizeOf b (blend u v ζ) j =
      Profile.sizeOf b u j * reading u v ζ j ^ 2 := by
  have he : blend u v ζ j = (‖u j‖ : ℂ) * (unit (u j) + ζ * unit (v j)) := by
    rw [mul_add,unit_mul,mul_left_comm,← hn,unit_mul]
    rfl
  rw [Profile.sizeOf,Profile.sizeOf,mass,mass,he,Complex.normSq_mul,Complex.normSq_eq_norm_sq,
    Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,reading,test]
  ring

def cost (x : Fin n → ℝ) (u v : Fin n → ℂ) (a : ℝ) (B : Block b) :=
  shapeB x u a B + shapeB x (blend u v 1) a B + shapeB x (blend u v Complex.I) a B

def relative (u v : Fin n → ℂ) (j : Fin n) : ℂ := unit (u j) * conj (unit (v j))

def phaseChoice (x : Fin n → ℝ) (u v : Fin n → ℂ) (a : ℝ) (B : Block b) : ℂ := by
  classical
  exact if B ∈ retained x b u then
    relative u v (B.site (first B)) * rotation v a B else 1

namespace Setup
variable (h : Setup x b a μ)
include h

lemma reading_eq (p : Partner x b μ u v) (hB : B ∈ retained x b u) (ζ : ℂ) (i : Fin B.len) :
    ratio (B.weights (blend u v ζ)) (B.model a) i =
      ratio (B.weights u) (B.model a) i * reading u v ζ (B.site i) := by
  have he : B.weights (blend u v ζ) i =
      B.weights u i * reading u v ζ (B.site i)^2 :=
    blend_weight (p.norm hB i) b ζ
  rw [ratio,ratio,he,mul_div_right_comm,
    Real.sqrt_mul (div_nonneg (h.point_nn u i) ((B.model_range h.crossing.test).pos i).le),
    Real.sqrt_sq (show 0 ≤ reading u v ζ (B.site i) from test_nn _ _ _)]

lemma weighted_test (p : Partner x b μ u v) (hB : B ∈ retained x b u)
    (hz : ‖ζ‖ = 1) (i j : Fin B.len) :
    weightB u B * (reading u v ζ (B.site i) - reading u v ζ (B.site j))^2 ≤
      10^6 * (shapeB x u a B + shapeB x (blend u v ζ) a B) := by
  have hm := B.model_range h.crossing.test
  have hw : weightB u B ≤ 7000 * ratio (B.weights u) (B.model a) i ^ 2 := by
    have h' := (mem_iff.mp hB).2.2 i
    have hc := mul_le_mul_of_nonneg_right (hm i).2.le
      (sq_nonneg (ratio (B.weights u) (B.model a) i))
    rw [ratio_sq (h.point_nn u) hm] at hc
    linarith only [h',hc]
  have hi := h.ratio_le (B := B) (blend u v ζ) i
  have hj := h.ratio_le (B := B) (blend u v ζ) j
  rw [h.reading_eq p hB] at hi hj
  exact test_variation hw (test_nn _ _ _)
    (test_le (input_norm hB j) (p.unit_norm hB j) hz)
    (h.ratio_le u i) (h.ratio_le u j) hi hj

lemma relative_le (p : Partner x b μ u v) (hB : B ∈ retained x b u) (i j : Fin B.len) :
    weightB u B * ‖relative u v (B.site i) - relative u v (B.site j)‖^2 ≤
      10^7 * cost x u v a B := by
  have hp := polarize (input_norm hB i) (p.unit_norm hB i) (input_norm hB j) (p.unit_norm hB j)
  refine (mul_le_mul_of_nonneg_left hp (h.weight_nn _ _)).trans ?_
  have h₁ := h.weighted_test p hB (norm_one : ‖(1:ℂ)‖ = 1) i j
  have h₂ := h.weighted_test p hB Complex.norm_I i j
  unfold reading at h₁ h₂
  unfold cost
  linarith only [h₁,h₂,h.shape_nn u B,h.shape_nn (blend u v 1) B,
    h.shape_nn (blend u v Complex.I) B]

lemma choice_norm (p : Partner x b μ u v) (B : Block b) : ‖phaseChoice x u v a B‖ = 1 := by
  unfold phaseChoice
  split_ifs with he
  · rw [norm_mul,relative,rotation,rel_norm (input_norm he _) (p.unit_norm he _),
      rel_norm (p.unit_norm he _) (model_norm (B := B) h.crossing.test _),one_mul]
  exact norm_one

lemma phase_le (p : Partner x b μ u v) (hB : B ∈ retained x b u)
    {T : ℝ} (ht : 0 ≤ T) (hadj : Adjacent a v B T) (i : Fin B.len) :
    weightB u B * ‖unit (u (B.site i)) - phaseChoice x u v a B * modelUnit a i‖^2 ≤
      2 * (10^7 * cost x u v a B + 2000 * (weightB u B * T)) := by
  have hd : ‖relative u v (B.site (first B))‖ = 1 :=
    rel_norm (input_norm hB _) (p.unit_norm hB _)
  have h₁ := h.relative_le p hB i (first B)
  have h₂ := mul_le_mul_of_nonneg_left
    (aligned h.crossing.test p hB ht hadj i) (h.weight_nn u B)
  rw [phaseChoice,if_pos hB]
  refine (mul_le_mul_of_nonneg_left (transfer (p.unit_norm hB i) hd _ _ _)
    (h.weight_nn u B)).trans ?_
  unfold relative at h₁ ⊢
  linarith only [h₁,h₂]

lemma sum_cost (p : Partner x b μ u v) :
    (∑ B : Block b, cost x u v a B) ≤ 10^47 * defect x b u μ := by
  unfold cost
  rw [sum_add_distrib,sum_add_distrib]
  change Profile.distance x b u a + Profile.distance x b (blend u v 1) a +
    Profile.distance x b (blend u v Complex.I) a ≤ _
  linarith only [h.shape u,h.blend_shape p norm_one,h.blend_shape p Complex.norm_I,h.defect_nn u]

end Setup
end WeightedHilbert.Bearing.Polar
