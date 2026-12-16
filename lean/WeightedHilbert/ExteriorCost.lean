import Mathlib.Analysis.Real.Pi.Bounds
import WeightedHilbert.ExteriorDerivative
import WeightedHilbert.ExteriorRemainder

/-!
# The price of passing an entire group

Appendix C.2. The logarithmic derivative of the same rational function
as in the construction gives the leading term. No spacing, reflection
symmetry or special shape of the finite group is needed.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace WeightedHilbert.Exterior

variable {ι : Type} [Fintype ι]

def unseen (x m : ι → ℝ) (a z : ℝ) : ℝ :=
  ∑ i, if 2*z-a < x i then pole x m i z else 0

def price (x m : ι → ℝ) (a r : ℝ) : ℝ :=
  Real.log ((1 + density x m (a+r)) / (1 + unseen x m a (a+r))) / r^2

def charges (x m : ι → ℝ) (a : ℝ) (i : ι) : ℝ := pole x m i a
def invDist (x : ι → ℝ) (a : ℝ) (i : ι) : ℝ := 1 / (x i - a)

lemma at_left {x : ι → ℝ} {a : ℝ} (ha : ∀ i, a < x i) (m : ι → ℝ) (r : ℝ) :
    rem (charges x m a) (invDist x a) left r = density x m (a-r) := by
  unfold rem density
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : x i - a ≠ 0 := sub_ne_zero.mpr (ha i).ne'
  have he : (1 + 1/(x i-a)*r) = (x i-a+r)/(x i-a) := by field_simp
  unfold charges pole invDist left
  rw [he, sub_sq_comm a, div_pow, one_div, inv_div,
    show a-r-x i = -(x i-a+r) by ring, neg_sq]
  rw [div_mul_div_comm, mul_comm (m i), mul_div_mul_left _ _ (pow_ne_zero 2 hd)]

lemma at_right {x : ι → ℝ} {a : ℝ} (ha : ∀ i, a < x i) (m : ι → ℝ) (r : ℝ) :
    rem (charges x m a) (invDist x a) right r = unseen x m a (a+r) := by
  unfold rem unseen
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : 0 < x i - a := sub_pos.mpr (ha i)
  have he : 1/(x i-a)*r < 1/2 ↔ 2*(a+r)-a < x i := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hd]
    constructor <;> intro h <;> linarith
  unfold invDist right
  rw [if_congr he rfl rfl]
  split
  · rename_i h
    have hn : 0 < 1-1/(x i-a)*r := by linarith [he.mpr h]
    have ht : a+r-x i < 0 := by linarith [ha i]
    unfold charges pole
    rw [sub_sq_comm a]
    field_simp
    ring
  · rw [mul_zero]

private lemma log_split {s l r h : ℝ} (hs : 0 < s) (_hl : 0 < l)
    (hr : 0 < r) (hh : 0 < h) :
    Real.log (r/h) = Real.log (r/s) + Real.log (l/s) -
      (Real.log (h/s) + Real.log (l/s)) := by
  rw [Real.log_div hr.ne' hh.ne', Real.log_div hr.ne' hs.ne', Real.log_div hh.ne' hs.ne']
  ring

lemma price_identity {x m : ι → ℝ} {a : ℝ} (ha : ∀ i, a < x i) (hm : ∀ i, 0 ≤ m i)
    {r : ℝ} (hr : 0 < r) :
    price x m a r =
    paired (fun z => 1 + density x m z) a r - linearPart (charges x m a) (invDist x a) r +
    error (charges x m a) (invDist x a) r := by
  have hp (i : ι) : 0 < invDist x a i := div_pos zero_lt_one (sub_pos.mpr (ha i))
  have hn (z : ℝ) : 0 < 1 + density x m z :=
    add_pos_of_pos_of_nonneg zero_lt_one (density_nonneg x hm z)
  have hu : 0 < 1 + unseen x m a (a+r) := by
    refine add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => ?_)
    split
    · exact div_nonneg (hm i) (sq_nonneg _)
    · exact le_rfl
  rw [sub_add, ← pair_identity _ hp hr, at_left ha, at_right ha]
  change _ = paired _ a r - ((Real.log ((1+unseen x m a (a+r))/(1+density x m a)) +
    Real.log ((1+density x m (a-r))/(1+density x m a))) / r^2)
  dsimp only [price, paired]
  rw [log_split (hn a) (hn (a-r)) (hn (a+r)) hu, sub_div]

/-- A bound sensitive to the distribution of the distances. -/
theorem price_integral {x : ι → ℝ} {u : ι → ℂ} {a : ℝ}
    (hx : Function.Injective x) (hmax : IsPhaseMax x 1 u) (ha : ∀ i, a < x i) :
    IntegrableOn (price x (mass u) a) (Ioi 0) ∧
    ((∫ r in Ioi (0 : ℝ), price x (mass u) a r) - 2 * Real.pi * speed x u a) ∈
      Icc 0 (16/3 * density x (mass u) a * ∑ i, charges x (mass u) a i * invDist x a i) := by
  have hm (i : ι) : 0 ≤ mass u i := Complex.normSq_nonneg _
  have hb (i : ι) : 0 ≤ charges x (mass u) a i := div_nonneg (hm i) (sq_nonneg _)
  have hp (i : ι) : 0 < invDist x a i := div_pos zero_lt_one (sub_pos.mpr (ha i))
  obtain ⟨hi₁, he₁⟩ := derivative_integral hx hmax (fun i => (ha i).ne)
  obtain ⟨hi₂, he₂⟩ := linearPart_zero (charges x (mass u) a) hp
  obtain ⟨hi₃, he₃⟩ := error_integral hb hp
  have he : EqOn (price x (mass u) a)
      (fun r => paired (fun z => 1 + density x (mass u) z) a r -
        linearPart (charges x (mass u) a) (invDist x a) r +
        error (charges x (mass u) a) (invDist x a) r) (Ioi 0) :=
    fun r hr => price_identity ha hm (mem_Ioi.mp hr)
  have hk : IntegrableOn (fun r => paired (fun z => 1 + density x (mass u) z) a r -
      linearPart (charges x (mass u) a) (invDist x a) r) (Ioi 0) := hi₁.sub hi₂
  refine ⟨IntegrableOn.congr_fun (hk.add hi₃) he.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_add hk hi₃,
    integral_sub hi₁ hi₂, he₁, he₂, sub_zero, add_sub_cancel_left]
  exact he₃

/-- Formula (farprice), with the theorem valid at every positive distance. -/
theorem price_far {x : ι → ℝ} {u : ι → ℂ} {a y : ℝ}
    (hx : Function.Injective x) (hmax : IsPhaseMax x 1 u) (ha : ∀ i, a < x i)
    (hy : 0 < y) (h : ∀ i, invDist x a i ≤ y) :
    ((∫ r in Ioi (0 : ℝ), price x (mass u) a r) / (2*Real.pi) - speed x u a) ∈
      Icc 0 ((∑ i, mass u i)^2 * y^5) := by
  have hm (i : ι) : 0 ≤ mass u i := Complex.normSq_nonneg _
  have hc (i : ι) : 0 ≤ charges x (mass u) a i := div_nonneg (hm i) (sq_nonneg _)
  have hp (i : ι) : 0 ≤ invDist x a i := (div_pos zero_lt_one (sub_pos.mpr (ha i))).le
  have hs : 0 ≤ ∑ i, mass u i := Finset.sum_nonneg (fun i _ => hm i)
  have hb : density x (mass u) a ≤ (∑ i, mass u i) * y^2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [pole, sub_sq_comm a, show mass u i / (x i-a)^2 = mass u i * (invDist x a i)^2 by
      simp [invDist, div_eq_mul_inv]]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp i) (h i) 2) (hm i)
  have hw : (∑ i, charges x (mass u) a i * invDist x a i) ≤ (∑ i, mass u i) * y^3 := by
    calc
      _ ≤ density x (mass u) a * y := by
        rw [density, Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hc i)
      _ ≤ ((∑ i, mass u i) * y^2) * y := mul_le_mul_of_nonneg_right hb hy.le
      _ = _ := by ring
  have hn : 0 ≤ ∑ i, charges x (mass u) a i * invDist x a i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hc i) (hp i))
  obtain ⟨hl, hu⟩ := (price_integral hx hmax ha).2
  have hd : 0 < 2 * Real.pi := by positivity
  constructor
  · rw [sub_nonneg, le_div_iff₀ hd, mul_comm]
    exact sub_nonneg.mp hl
  · rw [sub_le_iff_le_add, div_le_iff₀ hd, add_mul, ← sub_le_iff_le_add, mul_comm (speed x u a)]
    refine hu.trans ?_
    calc
      _ ≤ (2*Real.pi * ((∑ i, mass u i)*y^2)) * ((∑ i, mass u i)*y^3) :=
        mul_le_mul (mul_le_mul (by linarith [Real.pi_gt_three]) hb (density_nonneg _ hm _)
          hd.le) hw hn (by positivity)
      _ = _ := by ring

end WeightedHilbert.Exterior

