import WeightedHilbert.GapPlan
import WeightedHilbert.EntropyError

/-!
# The integral of the entropy error

The two directional costs and their unused parts are recorded on the
partially shortened configuration. The error is nonnegative almost
everywhere, including in the presence of zero coefficients.
-/
noncomputable section
open MeasureTheory Set Filter Finset
namespace WeightedHilbert.Gap.Plan
open Stopping Strings
open scoped Classical

variable {n : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {a μ : ℝ}
  (p : Plan x b u a)

def cost (i : Fin n) : ℝ → ℝ :=
  siteCharge p.y b p.r p.l (forward p.y b) (backward p.y b) i

def X (i : Fin n) (z : ℝ) := pole p.y (mass u) i z * p.cost i z
def err (z : ℝ) := (∑ i, p.X i z) - entropy p.y (mass u) 0 z

theorem X_int (i : Fin n) : Integrable (p.X i) := by
  have he : p.X i = fun z => mass u i *
      (siteCharge p.y b (newR x b p.r p.l) (newL x b p.r p.l)
        (forward p.y b) (backward p.y b) i z / (z - p.y i)^2) := by
    funext z
    change (mass u i / (z-p.y i)^2) * p.cost i z = mass u i * (p.cost i z / (z-p.y i)^2)
    ring
  rw [he]
  exact (cost_integral p.mono p.spaced.pos p.use.goodR p.use.goodL i).1.const_mul _

theorem err_int : Integrable p.err :=
  (integrable_finset_sum univ (fun i _ => p.X_int i)).sub
    (entropy_integrable phaseIdentity phaseMaximum p.mono.injective (mass_nonneg u) le_rfl)

theorem err_sum :
    (∫ z, p.err z) = (∑ i, ∫ z, p.X i z) - 2 * Real.pi * energy p.y (mass u) 0 := by
  have h := entropy_integrable phaseIdentity phaseMaximum p.mono.injective
    (mass_nonneg u) (show (0:ℝ) ≤ 0 from le_rfl)
  rw [energy, mul_div_cancel₀ _ (by positivity : 2*Real.pi ≠ 0)]
  unfold err
  rw [integral_sub (integrable_finset_sum univ (fun i _ => p.X_int i)) h,
    integral_finset_sum univ (fun i _ => p.X_int i)]

lemma point (z : ℝ) : p.err z =
    remainder (fun i => pole p.y (mass u) i z) (fun i => p.cost i z) := by
  simp only [err,X,remainder,entropy,density,zero_add,show phi 0 = 0 by simp [phi],sub_zero]

lemma subprob :
    ∀ᵐ z : ℝ, (∑ i, Real.exp (-p.cost i z)) ≤ 1 := by
  filter_upwards [ae_distinct p.mono.injective] with z hz
  have h := total_probability Finset.univ _
    (fun i => exponent (newR x b p.r p.l i) (newL x b p.r p.l i)
      (forward p.y b i) (backward p.y b i) (p.y i) (b i) z) hz.1
    (fun i => exponent_pos (p.use.goodR i) (p.use.goodL i) (p.spaced.pos i) (hz.2 i))
  exact (le_add_of_nonneg_right (Real.exp_pos _).le).trans_eq h

theorem err_nonneg : ∀ᵐ z : ℝ, 0 ≤ p.err z := by
  filter_upwards [p.subprob] with z hz
  rw [p.point,remainder]
  exact sub_nonneg.mpr (entropy_le_cost _ _ (fun i => div_nonneg (mass_nonneg _ _) (sq_nonneg _)) hz)

theorem pair {i j : Fin n} (h : i ≠ j) :
    ∀ᵐ z : ℝ, (√(pole p.y (mass u) i z) * √(Real.exp (-p.cost j z)) -
      √(pole p.y (mass u) j z) * √(Real.exp (-p.cost i z)))^2 ≤ 2*p.err z := by
  filter_upwards [p.subprob] with z hz
  rw [p.point]
  exact pair_error (fun i => pole p.y (mass u) i z) _ (fun i => div_nonneg (mass_nonneg u i) (sq_nonneg _)) hz h

def cheap (i : Fin n) := if Modest (p.r i) (p.l i) then mass u i / b i else 0

theorem cheap_nonneg (i : Fin n) : 0 ≤ p.cheap i := by
  unfold cheap
  split
  · exact div_nonneg (mass_nonneg _ _) (p.spaced.pos _).le
  · exact le_rfl

theorem small_cost (h : Crossing a μ) (hx : StrictMono x) (hb : Admissible x b) (i : Fin n) :
    (∫ z, p.X i z) + (1/10^7) * p.cheap i +
      (1/10^6) * ((right x b i + left x b i) * (mass u i / b i)) ≤
      2 * Real.pi * μ * (mass u i / b i) := by
  have hi := site_bound p.mono p.spaced.toAdmissible p.use i
  have hm := div_nonneg (mass_nonneg u i) (p.spaced.pos i).le
  have ha : (∫ z, p.X i z) ≤
      ((newR x b p.r p.l i).T + (newL x b p.r p.l i).T) * (mass u i / b i) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hi hm)
    have hx : p.X i = fun z => mass u i * (p.cost i z / (z-p.y i)^2) := by
      funext z; unfold X pole; ring
    change _ ≤ (b i * (∫ z, p.cost i z / (z-p.y i)^2)) * (mass u i / b i)
    rw [hx,integral_const_mul]
    exact le_of_eq (by have hb := p.spaced.pos i; field_simp)
  have hh : (49:ℝ)/10^9 ≤ μ-tabLevel := by
    have hd := h.digits.1
    norm_num [Pencil.L] at hd
    unfold tabLevel
    linarith
  unfold cheap
  split
  · rename_i hlow
    have he : (newR x b p.r p.l i).T + (newL x b p.r p.l i).T + 1/10^7 +
        (1/10^6) * (right x b i + left x b i) ≤ 2 * Real.pi * μ := by
      simp only [newR,newL,debit,discount,if_pos hlow,sub_zero]
      unfold Modest at hlow
      have hg := mul_le_mul (show (3:ℝ) ≤ Real.pi by linarith only [Real.pi_gt_d4])
        hh (by norm_num) Real.pi_pos.le
      linarith only [hlow,hg,(right_range hx hb i).2,(left_range hx hb i).2]
    have h' := mul_le_mul_of_nonneg_right he hm
    linarith only [h',ha]
  · have hs : siteLevel b a i ≤ μ := by
      unfold siteLevel
      split_ifs
      · exact h.left.le
      · exact h.right.le
      · linarith only [hh]
    have hd := p.prices i
    have hp : 2 * Real.pi ≠ 0 := by positivity
    rw [rate,h.at_min,mul_sub,mul_div_cancel₀ _ hp] at hd
    have he : (newR x b p.r p.l i).T + (newL x b p.r p.l i).T +
        (1/10^6) * (right x b i + left x b i) ≤ 2 * Real.pi * μ := by
      linarith only [hd,mul_le_mul_of_nonneg_left hs Real.pi_pos.le]
    rw [mul_zero,add_zero]
    linarith only [ha,mul_le_mul_of_nonneg_right he hm]

theorem integral_budget (h : Crossing a μ) (hx : StrictMono x) (hb : Admissible x b) :
    (∫ z, p.err z) + (1/10^7) * (∑ i, p.cheap i) + (1/10^6)*total x b u ≤
      2*Real.pi * (μ * W b u - |H x u|) := by
  have hm := sum_le_sum (s := univ) fun i _ => p.small_cost h hx hb i
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hm
  have hh := (abs_H_le_energy phaseIdentity phaseMaximum hx.injective u).trans p.move
  rw [p.err_sum,W,weight,total]
  linarith only [hm,mul_le_mul_of_nonneg_left hh Real.pi_pos.le]

end WeightedHilbert.Gap.Plan
