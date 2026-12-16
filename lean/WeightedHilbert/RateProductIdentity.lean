import WeightedHilbert.RateProductConstant
import WeightedHilbert.RateProductMass

/-!
# Exact formulas for a collection of progression copies

A block has its original regular term at its own poles. At all other
sites the rational factor is nonzero by the quantitative separation.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators
namespace WeightedHilbert.Rate.Product

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n k : ℕ}
variable {a μ C ε : ℝ} {v : Fin n → ℂ} {t r : ι → ℝ}

open Partial

variable {B : ι} {j : Fin n}

def X (t r : ι → ℝ) (n : ℕ) (B : ι) (j : Fin n) : ℂ := sites t r n (B,j)
def U (r : ι → ℝ) (v : Fin n → ℂ) (B : ι) (j : Fin n) : ℂ := (r B:ℂ) * v j

omit [Fintype ι] [DecidableEq ι] in
lemma distinct (hp : Spacing t r) (hn : n ≤ 43) : Apart (X t r n) := by
  intro B A h j l
  exact fun he => site_ne hp hn (i := (B,j)) h.symm l (Complex.ofReal_injective he)

omit [Fintype ι] [DecidableEq ι] in
lemma self_inj (hp : Spacing t r) (n : ℕ) (B : ι) :
    Function.Injective (X t r n B) := by
  intro j l he
  have hh : sites t r n (B,j) = sites t r n (B,l) := Complex.ofReal_injective he
  have h0 := (radius_pos hp B).ne'
  simp only [sites, add_right_inj, mul_right_inj' h0, mid, sub_left_inj,
    grid, add_left_inj, Nat.cast_inj] at hh
  exact Fin.ext hh

lemma cauchy_moment (t r : ι → ℝ) (v : Fin n → ℂ) (z : ℂ) :
    cauchy (sites t r n) (weightVec t r v) 1 z =
      1 + Complex.I * moment (X t r n) (U r v) Finset.univ (first z) := by
  simp only [cauchy, Complex.ofReal_one, Fintype.sum_prod_type, moment, first, mul_one_div]
  rfl

/-- Partial fractions, away from the poles, as a complex rational identity. -/
theorem product_identity (hp : Spacing t r) (hv : ProductData a μ v) {z : ℂ}
    (hz : ∀ i, z ≠ (sites t r n i : ℂ)) :
    (∏ B, factor t r v B z) = cauchy (sites t r n) (weightVec t r v) 1 z := by
  rw [cauchy_moment]
  exact (represents (w := U r v) (distinct hp hv.size) (s := Finset.univ)
    (z := z) (fun A _ j => hz (A,j))).symm

theorem sum_weights (hp : Spacing t r) (hv : ProductData a μ v) :
    (∑ i, weightVec t r v i) = ((a * ∑ B, len r n B : ℝ):ℂ) := by
  rw [Fintype.sum_prod_type]
  refine (sum_coeff (X t r n) (U r v) (distinct hp hv.size) Finset.univ).trans ?_
  rw [Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  simp only [U, ← Finset.mul_sum, hv.sum, len, Complex.ofReal_mul]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma self_factor (hp : Spacing t r) (hv : ProductData a μ v) (B : ι) (j : Fin n) :
    factor t r v B (sites t r n (B,j)) =
      ((μ - a * endWeight n j : ℝ):ℂ) * v j := by
  rw [← hv.solve j, factor, cauchy, Complex.ofReal_one]
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  have he : (sites t r n (B,j):ℂ) - sites t r n (B,l) =
      (r B:ℂ) * ((grid n j:ℂ) - grid n l) := by
    simp only [sites, mid, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  rw [he, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (radius_pos hp B).ne')]

def active (t r : ι → ℝ) (v : Fin n → ℂ) (i : ι × Fin n) : ℂ :=
  ∑ A ∈ Finset.univ.erase i.1,
    second t r v A (sites t r n i) / factor t r v A (sites t r n i)

/-- The constant term at the pole i is computed with its singular summand set to zero. -/
theorem product_site (hp : Spacing t r) (hv : ProductData a μ v)
    (i : ι × Fin n) :
    cauchy (sites t r n) (weightVec t r v) 1 (sites t r n i) = weightVec t r v i *
      (((μ - a * endWeight n i.2 : ℝ):ℂ) / (r i.1:ℂ) + active t r v i) := by
  obtain ⟨B,j⟩ := i
  rw [cauchy_moment]
  have h : 1 + Complex.I * moment (X t r n) (U r v) Finset.univ
      (first (sites t r n (B,j))) =
      multiplier t r v (B,j) * (factor t r v B (sites t r n (B,j)) +
        (r B:ℂ) * v j * active t r v (B,j)) :=
    constant_at (w := U r v) (distinct hp hv.size) (Finset.mem_univ B) (self_inj hp n B)
      j (fun A ha => factor_ne hp hv (i := (B,j)) (Finset.mem_erase.mp ha).1)
  rw [h, self_factor hp hv, weightVec]
  dsimp only
  have hh := Complex.ofReal_ne_zero.mpr (radius_pos hp B).ne'
  field_simp

end WeightedHilbert.Rate.Product
