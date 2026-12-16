import WeightedHilbert.RegularExactSolution
import WeightedHilbert.StoppingFormula

/-!
# The individual passing exponents

Section 8.2. Both integrability assertions follow by domination by the
exact logarithms from Section 2. This avoids asymptotic estimates.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators
namespace WeightedHilbert.Regular

open Stopping
variable {n : ℕ}

/-- For arbitrary visit order d the denominator counts exactly the later sites. -/
def later {ι : Type} (s : Finset ι) (d p : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ s, if d i < d j then p j else 0

def passLog {ι : Type} (s : Finset ι) (d p : ι → ℝ) (i : ι) : ℝ :=
  Real.log (1 + p i / (1 + later s d p i))

lemma later_nonneg {ι : Type} (s : Finset ι) (d : ι → ℝ) {p : ι → ℝ}
    (hp : ∀ j, 0 ≤ p j) (i : ι) : 0 ≤ later s d p i := by
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact hp j
  · exact le_rfl

lemma later_add_le {ι : Type} [Fintype ι] (d : ι → ℝ) {p : ι → ℝ}
    (hp : ∀ j, 0 ≤ p j) (i : ι) :
    later Finset.univ d p i + p i ≤ ∑ j, p j := by
  classical
  unfold later
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ p (Finset.mem_univ i), if_neg (lt_irrefl _), add_zero]
  apply add_le_add_right
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · exact le_rfl
  · exact hp j

lemma F_log_ratio {d b : ℝ} (hd : 0 < d) (hb : 0 < b) :
    F (Real.log (1 + d / b)) = Real.log ((b + d) / d) := by
  rw [F, Real.exp_neg, Real.exp_log (by positivity),
    show 1 - (1 + d / b)⁻¹ = ((b + d) / d)⁻¹ by field_simp; ring,
    Real.log_inv, neg_neg]

lemma measurable_K (m : Fin n → ℝ) (i : Fin n) : Measurable (K m i) := by
  unfold K
  refine Measurable.log (measurable_const.add (Measurable.div (by fun_prop)
    (measurable_const.add (Finset.measurable_sum _ fun j _ => ?_))))
  apply Measurable.ite
  · have h₁ : MeasurableSet {v : ℝ | grid n j < grid n i} :=
      measurableSet_lt measurable_const measurable_const
    have h₂ : MeasurableSet {v : ℝ | grid n i + 2 * v < grid n j} :=
      measurableSet_lt (by fun_prop) measurable_const
    exact h₁.union h₂
  · unfold pole
    fun_prop
  · exact measurable_const

lemma K_at (m : Fin n → ℝ) (i : Fin n) {v : ℝ} (hv : 0 < v) :
    K m i v = passLog Finset.univ (fun j => |grid n i + v - grid n j|)
      (fun j => pole (grid n) m j (grid n i + v)) i := by
  have h (j : Fin n) :
      |grid n i + v - grid n i| < |grid n i + v - grid n j| ↔
        grid n j < grid n i ∨ grid n i + 2 * v < grid n j := by
    rw [add_sub_cancel_left, abs_of_pos hv, lt_abs]
    constructor
    · rintro (h|h)
      · left
        linarith
      · right
        linarith
    · rintro (h|h)
      · left
        linarith
      · right
        linarith
  simp only [K, passLog, later, h]
  simp only [pole, add_sub_cancel_left]

lemma K_pos {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (i : Fin n) {v : ℝ} (hv : 0 < v) :
    0 < K m i v := by
  rw [K_at m i hv, passLog]
  apply Real.log_pos
  refine lt_add_of_pos_right _ (div_pos ?_ ?_)
  · simp only [pole, add_sub_cancel_left]
    exact div_pos (hm i) (by positivity)
  · exact add_pos_of_pos_of_nonneg zero_lt_one (later_nonneg _ _
      (fun j => div_nonneg (hm j).le (sq_nonneg _)) _)

lemma K_le {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (i : Fin n) {v : ℝ} (hv : 0 < v) :
    K m i v ≤ Real.log (1 + density (grid n) m (grid n i + v)) := by
  let d := fun j => |grid n i + v - grid n j|
  let p := fun j => pole (grid n) m j (grid n i + v)
  have hp (j : Fin n) : 0 ≤ p j := div_nonneg (hm j).le (sq_nonneg _)
  have hs := later_nonneg Finset.univ d hp i
  have hh : 0 < 1 + p i / (1 + later Finset.univ d p i) :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hp i) (by positivity))
  rw [K_at m i hv, passLog]
  apply Real.log_le_log hh
  refine add_le_add_left (le_trans ?_ (Finset.single_le_sum (s := Finset.univ)
    (f := p) (fun j _ => hp j) (Finset.mem_univ i))) _
  exact div_le_self (hp i) (le_add_of_nonneg_right hs)

lemma K_int {u : Fin n → ℂ} (hmax : IsPhaseMax (grid n) 1 u)
    (hm : ∀ i, 0 < mass u i) (i : Fin n) :
    IntegrableOn (K (mass u) i) (Ioi 0) := by
  refine Integrable.mono' (((reserve_integral hmax).1.comp_add_left (grid n i)).integrableOn)
    (measurable_K _ _).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_
  rw [Real.norm_eq_abs, abs_of_pos (K_pos hm i hv)]
  exact K_le hm i hv

lemma F_K_bounds {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (i : Fin n) {v : ℝ} (hv : 0 < v) :
    0 ≤ F (K m i v) ∧ F (K m i v) ≤
      Real.log ((1 + density (grid n) m (grid n i + v)) / pole (grid n) m i (grid n i + v)) := by
  let d := fun j => |grid n i + v - grid n j|
  let p := fun j => pole (grid n) m j (grid n i + v)
  have hp (j : Fin n) : 0 ≤ p j := div_nonneg (hm j).le (sq_nonneg _)
  have hs := later_nonneg Finset.univ d hp i
  have hi : 0 < p i := by
    simp only [p, pole, add_sub_cancel_left]
    exact div_pos (hm i) (by positivity)
  have hb : 0 < 1 + later Finset.univ d p i := by positivity
  rw [K_at m i hv, passLog, F_log_ratio hi hb]
  constructor
  · exact Real.log_nonneg ((one_le_div hi).mpr (le_add_of_nonneg_left hb.le))
  · apply Real.log_le_log (div_pos (add_pos hb hi) hi)
    rw [add_assoc]
    exact div_le_div_of_nonneg_right (add_le_add_left (later_add_le d hp i) 1) hi.le

lemma A_int {u : Fin n → ℂ} (hmax : IsPhaseMax (grid n) 1 u)
    (hm : ∀ i, 0 < mass u i) (i : Fin n) :
    IntegrableOn (fun v => F (K (mass u) i v) / v ^ 2) (Ioi 0) := by
  have hs := (siteLaw _ (grid_order n).injective u 1 zero_le_one hmax i
    (Complex.normSq_pos.mp (hm i))).1
  have hmeas : Measurable (fun v => F (K (mass u) i v) / v ^ 2) := by
    have hk := measurable_K (mass u) i
    unfold F
    fun_prop
  refine Integrable.mono' ((hs.comp_add_left (grid n i)).integrableOn)
    hmeas.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_
  obtain ⟨h₁, h₂⟩ := F_K_bounds hm i hv
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h₁ (sq_nonneg _))]
  simp only [siteLog, one_pow, add_sub_cancel_left]
  exact div_le_div_of_nonneg_right h₂ (sq_nonneg _)

lemma J₀_nonneg {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (i : Fin n) (y : ℝ) :
    0 ≤ J₀ m i y := by
  refine add_nonneg (setIntegral_nonneg measurableSet_Ioi ?_)
    (setIntegral_nonneg measurableSet_Ioo ?_)
  · exact fun v hv => div_nonneg (K_pos hm i hv).le (sq_nonneg _)
  · exact fun v hv => div_nonneg (K_pos hm i.rev hv.1).le (sq_nonneg _)

lemma P_pos {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {D : ℝ} (hD : 0 < D)
    (i : Fin n) {y : ℝ} (hy : 0 ≤ y) : 0 < P m D i y := by
  have h : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have hn : 0 ≤ (n : ℝ) - 1 - i.val := by linarith
  refine add_pos_of_pos_of_nonneg (div_pos hD (by positivity)) (Finset.sum_nonneg ?_)
  intro j _
  split_ifs
  · exact mul_nonneg (div_nonneg hy (sq_nonneg _)) (J₀_nonneg hm _ _)
  · exact le_rfl

end WeightedHilbert.Regular
