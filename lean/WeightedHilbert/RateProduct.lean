import WeightedHilbert.RateProductIdentity
import WeightedHilbert.RateProductScale

/-!
# The error in the product construction

The coefficient of the exterior integral cancels the contribution from
all other occupied intervals, up to the fourth-order remainder.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators
namespace WeightedHilbert.Rate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n k : ℕ}
variable {a μ C ε : ℝ} {v : Fin n → ℂ} {t r : ι → ℝ}

namespace Product

lemma cauchy_sum {α : Type} [Fintype α] (x : α → ℝ) (u : α → ℂ) :
    (∑ i, (cauchy x u 1 (x i) * conj (u i)).re) = (∑ i, u i).re + H x u := by
  have he : (∑ i, cauchy x u 1 (x i) * conj (u i)) = conj (∑ i, u i) + cForm x u := by
    simp only [cauchy,Complex.ofReal_one,add_mul,one_mul,Finset.sum_add_distrib,map_sum]
    congr 1
    unfold cForm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_sub]
    ring
  rw [← Complex.re_sum,he,Complex.add_re,Complex.conj_re,H]

lemma product_real (hp : Spacing t r) (hv : ProductData a μ v)
    (i : ι × Fin n) :
    (cauchy (sites t r n) (weightVec t r v) 1 (sites t r n i) *
      conj (weightVec t r v i)).re =
    mass (weightVec t r v) i * ((μ-a*endWeight n i.2) / r i.1 + (active t r v i).re) := by
  rw [product_site hp hv, mul_right_comm, Complex.mul_conj, Complex.re_ofReal_mul,
    Complex.add_re, ← Complex.ofReal_div, Complex.ofReal_re,mass]

lemma re_total (hp : Spacing t r) (hv : ProductData a μ v)
    (hL : spanLength (sites t r n) (radii r n) = ∑ B, len r n B) :
    (∑ i, weightVec t r v i).re = a * spanLength (sites t r n) (radii r n) := by
  rw [sum_weights hp hv, Complex.ofReal_re,hL]

def discrepancy (t r : ι → ℝ) (v : Fin n → ℂ) (a : ℝ) (i : ι × Fin n) : ℝ :=
  a * (∑ A ∈ Finset.univ.erase i.1, charge t r n A (sites t r n i)) -
    (active t r v i).re

theorem cancellation (hp : Spacing t r) (hv : ProductData a μ v)
    (hL : spanLength (sites t r n) (radii r n) = ∑ B, len r n B)
    (hV : exterior (sites t r n) (radii r n) (mass (weightVec t r v)) =
      ∑ i, mass (weightVec t r v) i * (endWeight n i.2 / r i.1 -
        ∑ A ∈ Finset.univ.erase i.1, charge t r n A (sites t r n i))) :
    μ * W (radii r n) (weightVec t r v) + a * spanLength (sites t r n) (radii r n) -
        a * exterior (sites t r n) (radii r n) (mass (weightVec t r v)) -
        phase (sites t r n) 1 (weightVec t r v) =
      ∑ i, mass (weightVec t r v) i * discrepancy t r v a i := by
  have hr := re_total hp hv hL
  have he := cauchy_sum (sites t r n) (weightVec t r v)
  simp only [product_real hp hv,hr] at he
  rw [phase,hr]
  have h : a * spanLength (sites t r n) (radii r n) + H (sites t r n) (weightVec t r v) =
      ∑ i, mass (weightVec t r v) i * ((μ-a*endWeight n i.2) / r i.1 +
        (active t r v i).re) := he.symm
  let W₀ := W (radii r n) (weightVec t r v)
  let L₀ := spanLength (sites t r n) (radii r n)
  let V₀ := exterior (sites t r n) (radii r n) (mass (weightVec t r v))
  let H₀ := H (sites t r n) (weightVec t r v)
  refine Eq.trans (b := μ * W₀ - a * V₀ - (a*L₀ + H₀)) (by dsimp [W₀,V₀,L₀,H₀]; ring) ?_
  unfold W₀ V₀ L₀ H₀
  rw [h,hV,W,weight,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold discrepancy radii
  ring

lemma discrepancy_bound (hp : Spacing t r) (hv : ProductData a μ v) (i : ι × Fin n) :
    |discrepancy t r v a i| * r i.1 ≤ 1000000000 *
      ∑ A ∈ Finset.univ.erase i.1, r i.1 * (r A)^3 / |t i.1 - t A|^4 := by
  rw [discrepancy,active,Complex.re_sum,abs_sub_comm,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (radius_pos hp _).le).trans
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun A ha => ?_
  apply (mul_le_mul_of_nonneg_right (site_fourth hp hv (i := i) (Finset.mem_erase.mp ha).1)
    (radius_pos hp i.1).le).trans_eq
  ring

end Product

open Product


/-- Formula (producterror) with the sum of individual block errors. -/
theorem product_error_local (hp : Spacing t r) (hv : ProductData a μ v)
    (hL : spanLength (sites t r n) (radii r n) = ∑ B, len r n B)
    (hV : exterior (sites t r n) (radii r n) (mass (weightVec t r v)) =
      ∑ i, mass (weightVec t r v) i * (endWeight n i.2 / r i.1 -
        ∑ A ∈ Finset.univ.erase i.1, charge t r n A (sites t r n i))) :
    |μ * W (radii r n) (weightVec t r v) + a * spanLength (sites t r n) (radii r n) -
        a * exterior (sites t r n) (radii r n) (mass (weightVec t r v)) -
        phase (sites t r n) 1 (weightVec t r v)| ≤
      1000000000 * ∑ B, (∑ j, mass (weightVec t r v) (B,j) / r B) *
        ∑ A ∈ Finset.univ.erase B, r B * (r A)^3 / |t B - t A|^4 := by
  rw [cancellation hp hv hL hV, Fintype.sum_prod_type, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun B _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  have hm : 0 ≤ mass (weightVec t r v) (B,j) := Complex.normSq_nonneg _
  have hr := radius_pos hp B
  rw [abs_mul, abs_of_nonneg hm,div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hr]
  apply le_trans _ (le_of_eq (by
    show mass (weightVec t r v) (B,j) * (1000000000 *
      ∑ A ∈ Finset.univ.erase B, r B * (r A)^3 / |t B - t A|^4) = _
    ring))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (discrepancy_bound hp hv (B,j)) hm

/-- Formula (producterror) after applying the fourth-power packing estimate. -/
theorem product_error (hp : Placed k C ε t r) (hv : ProductData a μ v)
    (hL : spanLength (sites t r n) (radii r n) = ∑ B, len r n B)
    (hV : exterior (sites t r n) (radii r n) (mass (weightVec t r v)) =
      ∑ i, mass (weightVec t r v) i * (endWeight n i.2 / r i.1 -
        ∑ A ∈ Finset.univ.erase i.1, charge t r n A (sites t r n i))) :
    |μ * W (radii r n) (weightVec t r v) + a * spanLength (sites t r n) (radii r n) -
        a * exterior (sites t r n) (radii r n) (mass (weightVec t r v)) -
        phase (sites t r n) 1 (weightVec t r v)| ≤
      1000000000 * C / (R k)^4 * W (radii r n) (weightVec t r v) := by
  apply (product_error_local (placed_spacing hp) hv hL hV).trans
  rw [W,weight,Fintype.sum_prod_type,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun B _ => ?_
  have hm : 0 ≤ ∑ j, mass (weightVec t r v) (B,j) / r B :=
    Finset.sum_nonneg fun j _ => div_nonneg (Complex.normSq_nonneg _) (radius_pos (placed_spacing hp) B).le
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hp.fourth B) hm)
    (by norm_num : (0:ℝ) ≤ 1000000000)).trans_eq
  simp only [radii]
  ring

end WeightedHilbert.Rate
