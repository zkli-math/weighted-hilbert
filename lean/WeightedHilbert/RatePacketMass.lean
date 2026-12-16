import WeightedHilbert.RatePacketExterior
import WeightedHilbert.RateProductMass

/-!
# Mass and sign bounds for both packets

After the multiplication each point in a copy of scale r has mass
between r² and 14r². Its contribution to the exterior differs from
the individual progression contribution by at most 15000 ε r.
-/
noncomputable section
open Set MeasureTheory Metric
namespace WeightedHilbert.Rate
namespace Packet
variable {I : Type} [Fintype I] [DecidableEq I]
variable {n k : ℕ} {a μ C ε : ℝ} {t r : I → ℝ} {v : Fin n → ℂ}

structure Copies (k : ℕ) (C ε a μ : ℝ) (t r : I → ℝ) (v : Fin n → ℂ) : Prop where
  place : Placed k C ε t r
  profile : ProductData a μ v
  positive : 0 < n
  lower : ∀ j, 3 ≤ mass v j
  nonneg : 0 ≤ ε
  small : ε ≤ 1/2000

lemma edge_bounds (j : Fin n) : 0 ≤ endWeight n j ∧ endWeight n j ≤ 2 := by
  have h₁ : (1:ℝ) ≤ j.val+1 := by simp
  have h₂ : (1:ℝ) ≤ (n:ℝ)-j.val := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast j.isLt
  unfold endWeight
  have h₃ := zero_lt_one.trans_le h₂
  exact ⟨by positivity, by linarith [one_div_le_one_div_of_le zero_lt_one h₁,
    one_div_le_one_div_of_le zero_lt_one h₂]⟩

omit [DecidableEq I] in
lemma scale_sum (r : I → ℝ) (n : ℕ) :
    (∑ i : I × Fin n, r i.1) = (n:ℝ) * ∑ i, r i := by
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  simp

namespace Copies
variable (p : Copies k C ε a μ t r v)
include p

lemma est_mass (i : I × Fin n) :
    r i.1 ^ 2 ≤ mass (weightVec t r v) i ∧
      mass (weightVec t r v) i ≤ 14 * r i.1 ^ 2 := by
  have h := abs_le.mp (product_mass p.place p.profile (by linarith [p.small]) i)
  have h₁ := mul_le_mul_of_nonneg_left (p.lower i.2) (sq_nonneg (r i.1))
  have h₂ := mul_le_mul_of_nonneg_left (p.profile.bound i.2) (sq_nonneg (r i.1))
  have h₃ := mul_le_mul_of_nonneg_right p.small
    (show 0 ≤ r i.1^2 * mass v i.2 by linarith [sq_nonneg (r i.1)])
  constructor <;> linarith [sq_nonneg (r i.1)]

lemma unit_mass (i : I × Fin n) : 1 ≤ mass (weightVec t r v) i := by
  exact le_trans (one_le_pow₀ (p.place.scale i.1).1) (p.est_mass i).1

lemma term (i : I × Fin n) :
    r i.1 ≤ mass (weightVec t r v) i / radii r n i ∧
      mass (weightVec t r v) i / radii r n i ≤ 14 * r i.1 := by
  rw [radii,le_div_iff₀ (r_pos p.place _),div_le_iff₀ (r_pos p.place _)]
  constructor <;> linarith [(p.est_mass i).1,(p.est_mass i).2]

lemma scales : 0 ≤ ∑ i, r i := Finset.sum_nonneg fun i _ => (r_pos p.place i).le

lemma weight_lo : (∑ i, r i) ≤ W (radii r n) (weightVec t r v) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast p.positive
  calc
    _ ≤ n * ∑ i,r i := le_mul_of_one_le_left p.scales h
    _ = ∑ i : I × Fin n, r i.1 := (scale_sum r n).symm
    _ ≤ _ := Finset.sum_le_sum (fun i _ => (p.term i).1)

lemma weight_hi : W (radii r n) (weightVec t r v) ≤ 602*(∑ i, r i) := by
  have h : (n:ℝ) ≤ 43 := by exact_mod_cast p.profile.size
  calc
    _ ≤ ∑ i : I × Fin n, 14 * r i.1 := Finset.sum_le_sum (fun i _ => (p.term i).2)
    _ = 14 * (n * ∑ i, r i) := by rw [← Finset.mul_sum,scale_sum]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right h p.scales]

lemma total_mass :
    (∑ i, mass (weightVec t r v) i) ≤ R k * W (radii r n) (weightVec t r v) := by
  rw [W,weight,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [radii,← mul_div_assoc,le_div_iff₀ (r_pos p.place i.1),mul_comm (R k)]
  exact mul_le_mul_of_nonneg_left (p.place.scale i.1).2 (zero_le_one.trans (p.unit_mass i))

lemma length :
    spanLength (sites t r n) (radii r n) = ((n:ℝ)+1) * ∑ i,r i := by
  rw [span p.place p.profile.size p.positive,Finset.mul_sum]
  rfl

lemma length_le :
    spanLength (sites t r n) (radii r n) ≤ 44 * W (radii r n) (weightVec t r v) := by
  rw [p.length]
  exact mul_le_mul (by linarith [show (n:ℝ) ≤ 43 by exact_mod_cast p.profile.size])
    p.weight_lo p.scales (by norm_num)


lemma site_error (i : I × Fin n) :
    |mass (weightVec t r v) i * (endWeight n i.2 / r i.1 -
        ∑ A ∈ Finset.univ.erase i.1, charge t r n A (sites t r n i)) -
      r i.1 * (endWeight n i.2 * mass v i.2)| ≤ 15000 * ε * r i.1 := by
  let T := ∑ A ∈ Finset.univ.erase i.1, charge t r n A (sites t r n i)
  let m := mass (weightVec t r v) i
  let h := endWeight n i.2
  have hr := r_pos p.place i.1
  have hm : 0 ≤ m := zero_le_one.trans (p.unit_mass i)
  have hm₀ : 0 ≤ mass v i.2 := by linarith [p.lower i.2]
  have he := p.nonneg
  have hh : 0 ≤ h ∧ h ≤ 2 := edge_bounds i.2
  have ht : 0 ≤ T ∧ r i.1 * T ≤ ε := charge_sum p.place p.profile.size i
  have h₁ : |(m - r i.1^2 * mass v i.2) * (h / r i.1)| ≤ 14000*ε*r i.1 := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hh.1 hr.le)]
    calc
      _ ≤ 1000*ε*(r i.1^2*mass v i.2) * (h/r i.1) := by
        exact mul_le_mul_of_nonneg_right (product_mass p.place p.profile
          (by linarith [p.small]) i) (div_nonneg hh.1 hr.le)
      _ ≤ 1000*ε*(r i.1^2*7) * (2/r i.1) := by
        gcongr
        · exact div_nonneg hh.1 hr.le
        · exact p.profile.bound _
        · exact hh.2
      _ = _ := by field_simp; ring
  have h₂ : |m*T| ≤ 14*ε*r i.1 := by
    rw [abs_of_nonneg (mul_nonneg hm ht.1)]
    calc
      _ ≤ 14*r i.1^2*T := mul_le_mul_of_nonneg_right (p.est_mass i).2 ht.1
      _ = 14 * (r i.1 * T) * r i.1 := by ring
      _ ≤ _ := by gcongr; exact ht.2
  change |m * (h / r i.1 - T) - r i.1 * (h * mass v i.2)| ≤ _
  rw [show m * (h / r i.1 - T) - r i.1 * (h * mass v i.2) =
    (m - r i.1^2 * mass v i.2) * (h / r i.1) - m*T by field_simp;ring]
  exact le_trans (abs_sub _ _) (by linarith [mul_nonneg he hr.le])

/-- The coefficient determining the sign is the diagonal term of the unit profile. -/
lemma exterior_error :
    |exterior (sites t r n) (radii r n) (mass (weightVec t r v)) -
      diag n v * (∑ i,r i)| ≤ 700000 * ε * ∑ i,r i := by
  have h : diag n v * (∑ i,r i) =
      ∑ i : I × Fin n, r i.1 * (endWeight n i.2 * mass v i.2) := by
    rw [Fintype.sum_prod_type,mul_comm,Finset.sum_mul]
    exact Finset.sum_congr rfl fun A _ => Finset.mul_sum _ _ _
  rw [exterior_formula p.place p.profile.size p.positive,h,← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ i : I × Fin n, 15000*ε*r i.1 := Finset.sum_le_sum (fun i _ => p.site_error i)
    _ = 15000*ε*(n * ∑ i,r i) := by rw [← Finset.mul_sum,scale_sum]
    _ ≤ _ := by
      have h₁ : (n:ℝ) ≤ 43 := by exact_mod_cast p.profile.size
      have h₂ := mul_nonneg p.nonneg p.scales
      linarith only [h₂,mul_le_mul_of_nonneg_right h₁ h₂]

end Copies
end Packet
end WeightedHilbert.Rate
