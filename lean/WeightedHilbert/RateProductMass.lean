import WeightedHilbert.RateProductGeometry

/-!
# Uniform perturbation of the coefficients

The sum of the relative radii controls each local product. The mass
estimate is valid even if a coefficient of the initial profile is zero.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators
namespace WeightedHilbert.Rate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n k : ℕ}
variable {a μ C ε : ℝ} {v : Fin n → ℂ} {t r : ι → ℝ}

open Product

omit [Fintype ι] in
lemma prod_near_one (s : Finset ι) (f : ι → ℂ)
    (hs : (∑ A ∈ s, ‖f A-1‖) ≤ 1/2) :
    ‖(∏ A ∈ s, f A) - 1‖ ≤ 2 * ∑ A ∈ s, ‖f A - 1‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert A s ha ih =>
    rw [Finset.sum_insert ha] at hs
    have hh : (∑ B ∈ s, ‖f B-1‖) ≤ 1/2 := by linarith [norm_nonneg (f A - 1)]
    let p := ∏ B ∈ s, f B
    have he : ‖p-1‖ ≤ 2 * ∑ B ∈ s, ‖f B-1‖ := ih hh
    have hp : ‖p‖ ≤ 2 := by
      have hu := norm_sub_norm_le p 1
      rw [norm_one] at hu
      linarith
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    change ‖f A * p - 1‖ ≤ _
    rw [show f A * p - 1 = (f A-1)*p + (p-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    linarith [mul_le_mul_of_nonneg_left hp (norm_nonneg (f A-1))]

lemma multiplier_bound_local (hp : Spacing t r) (hv : ProductData a μ v)
    (he : ε ≤ 1/1000) (i : ι × Fin n)
    (hsmall : ∑ A ∈ Finset.univ.erase i.1, r A / |t i.1 - t A| ≤ ε) :
    ‖multiplier t r v i - 1‖ ≤ 300 * ε := by
  let f := fun A => factor t r v A (sites t r n i)
  have hh : (∑ A ∈ Finset.univ.erase i.1, ‖f A-1‖) ≤ 150 * ε := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hsmall (by norm_num : (0:ℝ) ≤ 150))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun _ ha => factor_close hp hv (Finset.mem_erase.mp ha).1)
  apply (prod_near_one _ f (hh.trans (by linarith))).trans
  linarith only [hh]

theorem product_ratio_local (hp : Spacing t r) (hv : ProductData a μ v)
    (he : ε ≤ 1/1000) (i : ι × Fin n)
    (hsmall : ∑ A ∈ Finset.univ.erase i.1, r A / |t i.1 - t A| ≤ ε) (hi : v i.2 ≠ 0) :
    ‖weightVec t r v i / ((r i.1:ℂ)*v i.2) - 1‖ ≤ 300 * ε := by
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr (radius_pos hp i.1).ne') hi
  rw [weightVec, mul_div_cancel_left₀ _ hn]
  exact multiplier_bound_local hp hv he i hsmall

lemma multiplier_mass_local (hp : Spacing t r) (hv : ProductData a μ v)
    (he : ε ≤ 1/1000) (i : ι × Fin n)
    (hsmall : ∑ A ∈ Finset.univ.erase i.1, r A / |t i.1 - t A| ≤ ε) :
    |Complex.normSq (multiplier t r v i) - 1| ≤ 1000 * ε := by
  let p := multiplier t r v i
  have hh : |‖p‖ - 1| ≤ 300 * ε := by
    have h := (abs_norm_sub_norm_le p 1).trans (multiplier_bound_local hp hv he i hsmall)
    rwa [norm_one] at h
  have h0 : 0 ≤ ε := by linarith [abs_nonneg (‖p‖-1)]
  have ht : ‖p‖ + 1 ≤ 3 := by linarith [(abs_le.mp hh).2]
  rw [Complex.normSq_eq_norm_sq]
  change |‖p‖^2 - 1| ≤ _
  rw [show ‖p‖^2-1 = (‖p‖-1)*(‖p‖+1) by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖p‖+1)]
  exact (mul_le_mul hh ht (by positivity) (by positivity)).trans (by linarith)

theorem product_mass_local (hp : Spacing t r) (hv : ProductData a μ v)
    (he : ε ≤ 1/1000) (i : ι × Fin n)
    (hsmall : ∑ A ∈ Finset.univ.erase i.1, r A / |t i.1 - t A| ≤ ε) :
    |mass (weightVec t r v) i - r i.1 ^ 2 * mass v i.2| ≤
      1000 * ε * (r i.1 ^ 2 * mass v i.2) := by
  let m := r i.1 ^ 2 * mass v i.2
  have hm : 0 ≤ m := mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
  have hh : mass (weightVec t r v) i = m * Complex.normSq (multiplier t r v i) := by
    rw [mass, weightVec, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
    simp only [m,mass,pow_two]
  rw [hh]
  change |m * _ - m| ≤ _ * m
  rw [← mul_sub_one, abs_mul, abs_of_nonneg hm, mul_comm m]
  exact mul_le_mul_of_nonneg_right (multiplier_mass_local hp hv he i hsmall) hm

lemma multiplier_bound (hp : Placed k C ε t r) (hv : ProductData a μ v)
    (he : ε ≤ 1/1000) (i : ι × Fin n) :
    ‖multiplier t r v i - 1‖ ≤ 300 * ε :=
  multiplier_bound_local (placed_spacing hp) hv he i (hp.small i.1)

theorem product_ratio (hp : Placed k C ε t r) (hv : ProductData a μ v)
    (he : ε ≤ 1/1000) (i : ι × Fin n) (hi : v i.2 ≠ 0) :
    ‖weightVec t r v i / ((r i.1:ℂ)*v i.2) - 1‖ ≤ 300 * ε :=
  product_ratio_local (placed_spacing hp) hv he i (hp.small i.1) hi

lemma multiplier_mass (hp : Placed k C ε t r) (hv : ProductData a μ v)
    (he : ε ≤ 1/1000) (i : ι × Fin n) :
    |Complex.normSq (multiplier t r v i) - 1| ≤ 1000 * ε :=
  multiplier_mass_local (placed_spacing hp) hv he i (hp.small i.1)

theorem product_mass (hp : Placed k C ε t r) (hv : ProductData a μ v)
    (he : ε ≤ 1/1000) (i : ι × Fin n) :
    |mass (weightVec t r v) i - r i.1 ^ 2 * mass v i.2| ≤
      1000 * ε * (r i.1 ^ 2 * mass v i.2) :=
  product_mass_local (placed_spacing hp) hv he i (hp.small i.1)

end WeightedHilbert.Rate
