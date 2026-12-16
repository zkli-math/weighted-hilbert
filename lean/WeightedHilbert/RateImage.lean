import WeightedHilbert.RateDiscard

/-!
# Inversion about the observer

The map x ↦ b k / (x - x k) sends all other sites into [-1,1].
Its exact difference formula accounts for both factors of distance
in the received weight.
-/
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace WeightedHilbert.Rate
open Strings Stopping Regular Gap
variable {n m : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {a μ : ℝ} {f : Tab.Data.Files}

variable {T : ℝ} {i j k : Fin n}

def imagePoint (x b : Fin n → ℝ) (k i : Fin n) := b k / (x i - x k)

lemma image_bound (hb : Admissible x b) (hk : i ≠ k) :
    |imagePoint x b k i| ≤ 1 := by
  have h := hb.sep k i (Ne.symm hk)
  rw [abs_sub_comm] at h
  rw [imagePoint,abs_div,abs_of_pos (hb.pos k)]
  exact (div_le_one ((hb.pos k).trans_le h)).mpr h

lemma far_kernel (hb : Admissible x b) (hk : i ≠ k) (h : T*b i < |x i-x k|) :
    T * kernel x b i k ≤ 1 := by
  have h₁ := hb.sep k i (Ne.symm hk)
  rw [abs_sub_comm] at h₁
  have hd := (hb.pos k).trans_le h₁
  rw [kernel,← mul_div_assoc,← mul_assoc,div_le_iff₀ (by positivity),one_mul,sq]
  exact mul_le_mul h.le h₁ (hb.pos k).le hd.le

lemma image_formula (hx : StrictMono x) (hi : i ≠ k) (hj : j ≠ k) :
    (imagePoint x b k i-imagePoint x b k j)^2 =
        (|x i-x j|^2 * (b k)^2) / (|x i-x k|^2*|x j-x k|^2) := by
  have h₁ := sub_ne_zero.mpr (hx.injective.ne hi)
  have h₂ := sub_ne_zero.mpr (hx.injective.ne hj)
  simp only [imagePoint,sq_abs]
  field_simp
  ring

lemma image_separation (hx : StrictMono x) (hb : Admissible x b)
    (hi : retained x b T i) (hj : retained x b T j) (he : apart i j)
    (hi' : i ≠ k) (hj' : j ≠ k) :
    T * kernel x b i k * (T * kernel x b j k) ≤
      (imagePoint x b k i-imagePoint x b k j)^2 := by
  rw [image_formula hx hi' hj']
  have hd := spaced_keepers hb hi hj he
  have hq := mul_le_mul_of_nonneg_right hd (sq_nonneg (b k))
  calc
    _ = (T^2 * (b i * b j) * (b k)^2) / (|x i-x k|^2 * |x j-x k|^2) := by
      unfold kernel
      rw [← mul_div_assoc,← mul_div_assoc,div_mul_div_comm]; ring
    _ ≤ _ := div_le_div_of_nonneg_right hq (by positivity)

def outer (x b : Fin n → ℝ) (T : ℝ) (k : Fin n) :=
  (keepers x b T).filter fun i => apart i k ∧ T * b i < |x i-x k|

def logCost (N : ℕ) := (517/Real.log 2) * Real.log N

lemma far_sum {N : ℕ} (hn : n ≤ N) (hN : 2 ≤ N)
    (hx : StrictMono x) (hb : Admissible x b) (hT : 0 < T) (k : Fin n) :
    ∑ i ∈ outer x b T k, kernel x b i k ≤ logCost N / T := by
  have aux (i) (hi : i ∈ outer x b T k) :
      retained x b T i ∧ i ≠ k ∧ T*b i < |x i-x k| := by
    obtain ⟨hi,hik,hd⟩ := mem_filter.mp hi
    exact ⟨survives hi,apart_ne hik,hd⟩
  rw [le_div_iff₀ hT,mul_comm, mul_sum]
  exact sum_separated (z := imagePoint x b k) hn hN
    (fun i hi => image_bound hb (aux i hi).2.1)
    (fun i hi => ⟨mul_nonneg hT.le (kernel_nn hb i k),
      far_kernel hb (aux i hi).2.1 (aux i hi).2.2⟩)
    (fun i hi j hj he => image_separation hx hb
      (aux i hi).1 (aux j hj).1 he (aux i hi).2.1 (aux j hj).2.1)

lemma per_sender {N : ℕ} (hn : n ≤ N) (hN : 2 ≤ N)
    (hx : StrictMono x) (hb : Admissible x b) (hT : 0 < T)
    (u : Fin n → ℂ) (k : Fin n) :
    ∑ i ∈ keepers x b T, received x b u i k ≤
      T^2 * (∑ i, toll x b u i k) + logCost N / T * Profile.sizeOf b u k := by
  have ht : (∑ i ∈ keepers x b T, toll x b u i k) ≤ ∑ i, toll x b u i k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => toll_nn hb _ i k)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (far_sum hn hN hx hb hT k) (Profile.size_nonneg hb.pos u k)))
  rw [mul_sum,outer,sum_filter,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have ht' := mul_nonneg (sq_nonneg T) (toll_nn hb u i k)
  unfold received
  split_ifs with h h' h'
  · linarith only [ht']
  · have hd := le_of_not_gt (fun h₁ => h' ⟨h,h₁⟩)
    rw [zero_mul,add_zero]
    exact close_influx hb u (survives hi) h hd
  · exact (h h'.1).elim
  · simpa using ht'

theorem total_influx {N : ℕ} (hn : n ≤ N) (hN : 2 ≤ N)
    (hx : StrictMono x) (hb : Admissible x b) (hT : 0 < T) (u : Fin n → ℂ) :
    ∑ i ∈ keepers x b T, influx x b u i ≤
      T^2 * RateTravel.travel x b u + logCost N / T * W b u := by
  have h := sum_le_sum (s := univ) (fun k _ => per_sender hn hN hx hb hT u k)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm (f := fun k i => toll x b u i k),toll_sum] at h
  unfold influx
  rw [sum_comm]
  exact h

end WeightedHilbert.Rate
