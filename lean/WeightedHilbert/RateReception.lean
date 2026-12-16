import WeightedHilbert.RatePoles

/-!
# Integrating and adding the local errors

Use the intervals (x i, x i + b i), which are disjoint. This also
treats the last point. The non-model terms omitted from each window
are counted at most 85 times in total.
-/
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace WeightedHilbert.Rate
open Strings Stopping Regular Gap
variable {n m : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {a μ : ℝ} {f : Tab.Data.Files}

variable (p : Plan x b u a)
def band (x b : Fin n → ℝ) (i : Fin n) := Set.Ioo (x i) (x i + b i)

lemma bands_disjoint (hx : StrictMono x) (hb : Admissible x b) {i j : Fin n} (hij : i < j) :
    Disjoint (band x b i) (band x b j) := by
  have h := hb.sep i j hij.ne
  rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (hx hij))] at h
  apply Set.disjoint_left.mpr
  intro z hz hz'
  linarith only [h,show z < x i+b i from hz.2,show x j < z from hz'.1]

def raw (i : Fin n) := ∫ z in band x b i, p.err z

lemma raw_nn (i : Fin n) : 0 ≤ raw p i :=
  integral_nonneg_of_ae (ae_restrict_of_ae p.err_nonneg)

lemma raw_sum (hx : StrictMono x) (hb : Admissible x b) :
    (∑ i, raw p i) ≤ ∫ z, p.err z := by
  have hm : ∀ i ∈ (univ : Finset (Fin n)), MeasurableSet (band x b i) :=
    fun _ _ => measurableSet_Ioo
  have hd : (↑(univ : Finset (Fin n)) : Set (Fin n)).Pairwise
      (Function.onFun Disjoint (band x b)) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact bands_disjoint hx hb h
    · exact (bands_disjoint hx hb h).symm
  unfold raw
  rw [← integral_biUnion_finset univ hm hd (fun _ _ => p.err_int.integrableOn)]
  exact setIntegral_le_integral p.err_int p.err_nonneg

lemma small_sum (j : Fin n) : ∑ i, smallTerm p i j ≤ 85 * omitted p j := by
  let s := univ.filter fun i => ¬apart i j
  have h : s.card ≤ 85 :=
    window_card j _ (fun i hi h => (mem_filter.mp hi).2 ((apart_comm i j).mpr h))
  have ht : ∑ i, smallTerm p i j = ∑ _i ∈ s, omitted p j := by
    simp only [s,sum_filter,smallTerm,ite_not]
  rw [ht,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (omitted_nn p j)

def fee (i : Fin n) := raw p i + ∑ j, smallTerm p i j

lemma fee_nn (i : Fin n) : 0 ≤ fee p i :=
  add_nonneg (raw_nn p i) (sum_nonneg fun j _ => smallTerm_nn p i j)

lemma fee_sum (h : Crossing a μ) (hx : StrictMono x) (hb : Admissible x b) :
    ∑ i, fee p i ≤ 10^11 * loss μ x b u := by
  have hs := sum_le_sum (s := univ) fun j _ => small_sum p j
  rw [← mul_sum] at hs
  unfold fee
  rw [sum_add_distrib,sum_comm]
  have ho := sum_nonneg (s := univ) fun j _ => omitted_nn p j
  have he : 0 ≤ ∫ z, p.err z := integral_nonneg_of_ae p.err_nonneg
  linarith only [hs,ho,he,raw_sum p hx hb,loss_bounds p h hx hb]

lemma unmarked_fee {i : Fin n} (h : ¬ActiveBlock b i) :
    Profile.sizeOf b u i ≤ fee p i := by
  refine le_trans ?_ (le_add_of_nonneg_left (raw_nn p i))
  refine le_trans ?_ (single_le_sum (f := smallTerm p i)
    (fun j _ => smallTerm_nn p i j) (mem_univ i))
  rw [smallTerm,if_neg (by unfold apart; omega)]
  exact omitted_covers p i (fun h' => h h'.1)

def influx (x b : Fin n → ℝ) (u : Fin n → ℂ) (i : Fin n) :=
  ∑ j, received x b u i j

lemma outside_estimate (hb : Admissible x b) {i : Fin n} {z : ℝ} (hl : Localized x b i z) :
    b i * (∑ j ∈ (window p i)ᶜ, pole x (mass u) j z) ≤
      12 * ((∑ j, smallTerm p i j) + influx x b u i) := by
  rw [mul_sum,influx,← sum_add_distrib,mul_sum]
  refine (sum_le_sum fun j hj => outsider p hb hl hj).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ =>
    mul_nonneg (by norm_num) (add_nonneg (smallTerm_nn p _ _) (received_nn hb _ _ _)))

def receiptFactor := 80000 * factorLoss
lemma receiptFactor_pos : 0 < receiptFactor := mul_pos (by norm_num) factor_pos

theorem reception (ha : TestPoint a) (hx : StrictMono x) (hb : Admissible x b)
    (hy : p.y = x) (i : Fin n) :
    Profile.sizeOf b u i ≤ receiptFactor * (fee p i + influx x b u i) := by
  have hi := hb.pos i
  have hu := window_estimate p ha hx hb i
  rw [hy] at hu
  have he : Profile.sizeOf b u i / factorLoss ≤
      80000 * raw p i + 12 * ((∑ j, smallTerm p i j) + influx x b u i) := by
    refine Profile.from_interval p.err_int p.err_nonneg (lt_add_of_pos_right (x i) hi) ?_
    filter_upwards [hu,p.err_nonneg] with z hz hz'
    intro h
    rw [add_sub_cancel_left] at h ⊢
    rw [Profile.zone,Set.mem_Icc,le_div_iff₀ hi,div_le_iff₀ hi] at h
    have hs := hz (far_all hb h)
    have ht := single_le_sum (f := fun j => pole x (mass u) j z)
      (fun j _ => div_nonneg (mass_nonneg _ _) (sq_nonneg _)) (mem_univ i)
    have hw := (main_pole hb h u).1.trans (mul_le_mul_of_nonneg_left (ht.trans hs) hi.le)
    rw [mul_left_comm] at hw
    rw [div_le_iff₀ factor_pos,mul_comm _ factorLoss]
    refine hw.trans (mul_le_mul_of_nonneg_left ?_ factor_pos.le)
    linarith only [mul_nonneg hi.le hz',outside_estimate p hb h]
  have hs := sum_nonneg (s := univ) fun j _ => smallTerm_nn p i j
  have ht : 0 ≤ influx x b u i := sum_nonneg (fun j _ => received_nn hb u i j)
  rw [receiptFactor,fee,mul_comm (80000:ℝ),mul_assoc,mul_comm factorLoss,
    ← div_le_iff₀ factor_pos]
  linarith only [he,hs,ht]

end WeightedHilbert.Rate
