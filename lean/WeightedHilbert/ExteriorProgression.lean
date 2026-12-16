import WeightedHilbert.ExteriorCost
import WeightedHilbert.RegularEntranceUnroll

/-!
# The two expressions for the aggregate passing cost

First sum over the points strictly nearer than an exterior observer.
Then integrate by the two changes of variable already used for the gap tests.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace WeightedHilbert.Exterior
open Regular Stopping

variable {n : ℕ}

private lemma sum_prefix {ι : Type} [Fintype ι] (d p f : ι → ℝ) (t : ℝ)
    (hd : Function.Injective d) (hp : ∀ i, 0 < p i)
    (hf : ∀ i, f i = passLog Finset.univ d p i) :
    (∑ i, if d i < t then f i else 0) =
      Real.log ((1 + ∑ i, p i) / (1 + ∑ i, if d i < t then 0 else p i)) := by
  let s := Finset.univ.filter (fun i => ¬d i < t)
  have ht (i : ι) (hi : i ∈ s) : f i = passLog s d p i := by
    have hi' := (Finset.mem_filter.mp hi).2
    rw [hf]
    unfold passLog later s
    rw [Finset.sum_filter]
    have he (j : ι) :
        (if ¬ d j < t then if d i < d j then p j else 0 else 0) =
        (if d i < d j then p j else 0) := by
      by_cases h : d j < t
      · rw [if_neg (not_not.mpr h), if_neg (fun h' => hi' (h'.trans h))]
      · rw [if_pos h]
    simp_rw [he]
  have hn := (telescope s d p f hd hp ht).1
  have hu := (telescope Finset.univ d p f hd hp (fun i _ => hf i)).1
  have hsum : (∑ i, if d i < t then 0 else p i) = ∑ i ∈ s, p i := by simp only [s, Finset.sum_filter, ite_not]
  have hrem := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => d i < t) f
  rw [hsum, Real.log_div (add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hp i).le))).ne' (by
    exact (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (s := s)
      (fun i _ => (hp i).le))).ne'), ← hu, ← hn, eq_sub_iff_add_eq, ← Finset.sum_filter]
  exact hrem

private lemma closer {x a : ℝ} (h : a < x) (z : ℝ) :
    |z-x| < |z-a| ↔ x < 2*z-a := by
  rw [← sq_lt_sq]
  have he : (z-a)^2 - (z-x)^2 = (x-a)*(2*z-a-x) := by ring
  rw [← sub_pos, he, mul_pos_iff_of_pos_left (sub_pos.mpr h), sub_pos]

def allPass (m : Fin n → ℝ) (D a z : ℝ) :=
  ∑ i, passCost (ray m D i) (ray m D i.rev) 1 1 (grid n i) 1 a z

private lemma allPass_eq {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (href : ∀ i, m i.rev = m i) (D : ℝ) {a : ℝ} (ha : ∀ i, a < grid n i) :
    allPass m D a =ᵐ[volume] fun z =>
      Real.log ((1+density (grid n) m z)/(1+unseen (grid n) m a z)) / (z-a)^2 := by
  filter_upwards [ae_distinct (grid_order n).injective,
    Phase.ae_off (fun i => (grid n i+a)/2)] with z hz he
  have hp (i : Fin n) : 0 < pole (grid n) m i z :=
    div_pos (hm i) (sq_pos_of_ne_zero (sub_ne_zero.mpr (hz.2 i)))
  have hpre := sum_prefix (fun i => |z-grid n i|) (fun i => pole (grid n) m i z)
    (fun i => unitExponent m D i z) |z-a| hz.1 hp (fun i => exponent_passLog href D i z (hz.2 i))
  have hne (i : Fin n) : (if |z-grid n i| < |z-a| then 0 else pole (grid n) m i z) =
      (if 2*z-a < grid n i then pole (grid n) m i z else 0) := by
    simp only [closer (ha i)]
    have ht := he i
    split_ifs <;> first | rfl | (exfalso; apply ht; linarith)
  simp_rw [hne] at hpre
  unfold allPass passCost
  rw [← Finset.sum_div]
  exact congrArg (fun e => e / (z-a)^2) hpre

lemma total_price {u : Fin n → ℂ} (hmax : IsPhaseMax (grid n) 1 u)
    (hm : ∀ i, 0 < mass u i) (href : ∀ i, mass u i.rev = mass u i)
    (D : ℝ) {a : ℝ} (ha : ∀ i, a < grid n i) :
    (∫ r in Ioi (0 : ℝ), price (grid n) (mass u) a r) =
      ∑ i, (1/(grid n i-a)) * J₀ (mass u) i (1/(grid n i-a)) / (grid n i-a) := by
  let f (z : ℝ) := Real.log ((1+density (grid n) (mass u) z) /
    (1+unseen (grid n) (mass u) a z)) / (z-a)^2
  have hi (i : Fin n) (_ : i ∈ Finset.univ) := (unit_pass hmax hm D i (ha i)).1
  have he : allPass (mass u) D a =ᵐ[volume] f := allPass_eq hm href D ha
  have hf : Integrable f := (show Integrable (allPass (mass u) D a) from
    integrable_finset_sum _ hi).congr he
  have hk : EqOn (price (grid n) (mass u) a) (fun r => f (a+r) + f (a-r)) (Ioi 0) := by
    intro r hr
    have h' : 0 < r := hr
    have ht : unseen (grid n) (mass u) a (a-r) = density (grid n) (mass u) (a-r) := by
      exact Finset.sum_congr rfl fun i _ => if_pos (by linarith [ha i])
    have hn : 0 < 1 + density (grid n) (mass u) (a-r) :=
      add_pos_of_pos_of_nonneg zero_lt_one (density_nonneg _ (fun i => (hm i).le) _)
    simp only [price, f, ht, div_self hn.ne', Real.log_one, zero_div, add_zero, add_sub_cancel_left]
  rw [setIntegral_congr_fun measurableSet_Ioi hk, (combine hf a).2, ← integral_congr_ae he]
  unfold allPass
  rw [integral_finset_sum _ hi]
  exact Finset.sum_congr rfl fun i _ => (unit_pass hmax hm D i (ha i)).2

/-- First equality in (passgroup), including the terminal reserve. -/
theorem aggregate {u : Fin n → ℂ} (hmax : IsPhaseMax (grid n) 1 u)
    (hm : ∀ i, 0 < mass u i) (href : ∀ i, mass u i.rev = mass u i)
    (D : ℝ) (i : Fin n) (hi : i.val = 0) {y : ℝ} (hy : 0 < y) :
    (∫ r in Ioi (0 : ℝ), price (grid n) (mass u) (1-1/y) r) =
      y * B (ray (mass u) D i) (ray (mass u) D i.rev) y 1 -
        D/((n:ℝ)+1-(1-1/y)) := by
  have ha (j : Fin n) : 1-1/y < grid n j := by
    unfold grid
    linarith [Nat.cast_nonneg (α := ℝ) j.val, one_div_pos.mpr hy]
  have hr : y * (D/(1+n*y)) = D/((n:ℝ)+1-(1-1/y)) := by
    rw [show (n:ℝ)+1-(1-1/y) = (1+n*y)/y by field_simp; ring]
    rw [div_div_eq_mul_div, mul_div_assoc', mul_comm D]
  rw [total_price hmax hm href D ha, RegularEntrance.unroll _ D i hi hy,
    mul_add, hr, add_sub_cancel_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : grid n j - (1-1/y) = (1+j.val*y)/y := by
    unfold grid
    field_simp
    ring
  rw [hj, div_div_eq_mul_div (1:ℝ), one_mul]
  field_simp

/-- The exterior price comparison directly for the recursively defined function B. -/
theorem compare_price {u : Fin n → ℂ} (hmax : IsPhaseMax (grid n) 1 u)
    (hm : ∀ i, 0 < mass u i) (href : ∀ i, mass u i.rev = mass u i)
    (D : ℝ) (i : Fin n) (hi : i.val = 0) {y : ℝ} (hy : 0 < y) :
    ((y * B (ray (mass u) D i) (ray (mass u) D i.rev) y 1 -
       D/((n:ℝ)+1-(1-1/y))) / (2*Real.pi) - speed (grid n) u (1-1/y)) ∈
      Icc 0 ((∑ i, mass u i)^2 * y^5) := by
  have ha (j : Fin n) : 1-1/y < grid n j := by
    unfold grid
    linarith [Nat.cast_nonneg (α := ℝ) j.val, one_div_pos.mpr hy]
  rw [← aggregate hmax hm href D i hi hy]
  apply price_far (grid_order n).injective hmax ha hy
  intro j
  rw [invDist, div_le_iff₀ (sub_pos.mpr (ha j)), grid]
  have h : 0 ≤ (j.val : ℝ) * y := by positivity
  have e := mul_one_div_cancel hy.ne'
  nlinarith

end WeightedHilbert.Exterior

