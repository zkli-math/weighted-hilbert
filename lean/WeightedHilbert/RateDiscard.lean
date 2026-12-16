import WeightedHilbert.RateReception
import WeightedHilbert.RatePacking

/-!
# Throwing out points that have a large neighbor

The fourth-power estimate is summed with the observer in the second
slot. It bounds both the discarded weight and the contribution
received from short distances. Unlike the proof with distance annuli,
we discard also for neighbors with quite different spacings.
-/
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace WeightedHilbert.Rate
open Strings Stopping Regular Gap
variable {n m : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {a μ : ℝ} {f : Tab.Data.Files}

variable {T : ℝ} {i j : Fin n}

def retained (x b : Fin n → ℝ) (T : ℝ) (i : Fin n) : Prop :=
  ActiveBlock b i ∧ ∀ j, ActiveBlock b j → apart i j →
    T^4 * (b i * b j^3) < |x i - x j|^4

def keepers (x b : Fin n → ℝ) (T : ℝ) := univ.filter (retained x b T)

lemma survives {i : Fin n} (h : i ∈ keepers x b T) : retained x b T i := (mem_filter.mp h).2

def toll (x b : Fin n → ℝ) (u : Fin n → ℂ) (i j : Fin n) :=
  if ActiveBlock b i then
    if apart i j then Profile.sizeOf b u j * b j * b i^3 / |x i-x j|^4 else 0
  else 0

lemma toll_sum : ∑ i, ∑ j, toll x b u i j = RateTravel.travel x b u := by
  apply sum_congr rfl
  intro i _
  by_cases hi : ActiveBlock b i
  · simp only [toll,if_pos hi,apart]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  · simp only [toll,if_neg hi,sum_const_zero]

lemma toll_nn (hb : Admissible x b) (u : Fin n → ℂ) (i j : Fin n) :
    0 ≤ toll x b u i j := by
  have h := Profile.size_nonneg hb.pos u j
  have hi := hb.pos i
  have hj := hb.pos j
  unfold toll
  split_ifs <;> positivity

lemma travel_nn (hb : Admissible x b) (u : Fin n → ℂ) : 0 ≤ RateTravel.travel x b u := by
  rw [← toll_sum]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => toll_nn hb u _ _

lemma discarded_point (hb : Admissible x b) (u : Fin n → ℂ)
    (hi : ActiveBlock b i) (h : ¬retained x b T i) :
    Profile.sizeOf b u i ≤ T^4 * ∑ j, toll x b u j i := by
  have h' := mt (And.intro hi) h
  push Not at h'
  obtain ⟨j,hj,he,hg⟩ := h'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => toll x b u j i)
    (fun j _ => toll_nn hb u _ _) (mem_univ j)) (by positivity))
  have hd := (hb.pos i).trans_le (hb.sep i j (apart_ne he))
  have hw := Profile.size_nonneg hb.pos u i
  change Profile.sizeOf b u i ≤ T^4 * toll x b u j i
  rw [toll,if_pos hj,if_pos ((apart_comm j i).mpr he),abs_sub_comm,← mul_div_assoc,
      le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hg hw]

lemma discarded (p : Plan x b u a) (hb : Admissible x b) (T : ℝ) :
    W b u ≤ (∑ i ∈ keepers x b T, Profile.sizeOf b u i) + ∑ i, fee p i
      + T^4 * RateTravel.travel x b u := by
  rw [W,weight,keepers,sum_filter,← sum_add_distrib,← toll_sum,sum_comm (f := toll x b u),mul_sum,
      ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  change Profile.sizeOf b u i ≤ _
  have ht : 0 ≤ T^4 * ∑ j, toll x b u j i :=
    mul_nonneg (by positivity) (sum_nonneg (fun j _ => toll_nn hb u _ _))
  split_ifs with h
  · linarith only [fee_nn p i,ht]
  by_cases hi : ActiveBlock b i
  · linarith only [fee_nn p i,discarded_point hb u hi h]
  linarith only [unmarked_fee p hi,ht]

lemma spaced_keepers (hb : Admissible x b) (hi : retained x b T i)
    (hj : retained x b T j) (hij : apart i j) :
    T^2 * (b i * b j) ≤ |x i-x j|^2 := by
  have hi' := hi.2 j hj.1 hij
  have hj' := hj.2 i hi.1 ((apart_comm _ _).mp hij)
  rw [abs_sub_comm] at hj'
  have hbi := hb.pos i
  have hbj := hb.pos j
  have h₁ : (T^2 * (b i * b j))^2 ≤ (|x i-x j|^2)^2 := by
    rcases le_total (b i) (b j) with he|he
    · linarith only [hi',mul_le_mul_of_nonneg_left he
        (show 0 ≤ T^4*b i*b j^2 by positivity)]
    · linarith only [hj',mul_le_mul_of_nonneg_left he
        (show 0 ≤ T^4*b j*b i^2 by positivity)]
  nlinarith only [h₁,sq_nonneg |x i-x j|]

lemma close_influx (hb : Admissible x b) (u : Fin n → ℂ) (hi : retained x b T i)
    (he : apart i j) (h : |x i-x j| ≤ T * b i) :
    Profile.sizeOf b u j * kernel x b i j ≤ T^2 * toll x b u i j := by
  have hd := (hb.pos i).trans_le (hb.sep i j (apart_ne he))
  have hw := Profile.size_nonneg hb.pos u j
  have hi' := hb.pos i
  have hj' := hb.pos j
  have ht := pow_le_pow_left₀ hd.le h 2
  rw [toll,if_pos hi.1,if_pos he,kernel]
  field_simp
  nlinarith only [ht,mul_le_mul_of_nonneg_left ht hw,
    mul_le_mul_of_nonneg_left ht (mul_nonneg hw (mul_nonneg hi'.le hj'.le))]


end WeightedHilbert.Rate
