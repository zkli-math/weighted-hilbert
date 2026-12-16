import WeightedHilbert.ProfileOscillation

/-!
# Comparing with the prescribed profile

The natural scale factor is the weighted root mean square of the
ratios of square roots. It always lies between two of these ratios,
even for a block whose entire mass vanishes.
-/
noncomputable section
open Finset
namespace WeightedHilbert.Profile

variable {n : ℕ} {w m : Fin n → ℝ}

def ratio (w m : Fin n → ℝ) (i : Fin n) := √(w i/m i)
def rms (w m : Fin n → ℝ) := √((∑ i, w i)/(∑ i, m i))

lemma ratio_sq (hw : ∀ i, 0 ≤ w i) (hm : MassRange m) (i : Fin n) :
    m i * ratio w m i ^ 2 = w i := by
  rw [ratio,Real.sq_sqrt (div_nonneg (hw i) (hm.pos i).le),mul_div_cancel₀ _ (hm.pos i).ne']

lemma rms_sq (hw : ∀ i, 0 ≤ w i) (hm : MassRange m) (hn : 0 < n) :
    (∑ i, m i)*rms w m ^ 2 = ∑ i, w i := by
  have h : 0 < ∑ i, m i :=
    sum_pos (fun i _ => hm.pos i) ⟨⟨0,hn⟩,mem_univ _⟩
  rw [rms,Real.sq_sqrt (div_nonneg (sum_nonneg fun i _ => hw i) h.le),mul_div_cancel₀ _ h.ne']

lemma rms_between (hw : ∀ i, 0 ≤ w i) (hm : MassRange m) (hn : 0 < n) :
    (∃ i, ratio w m i ≤ rms w m) ∧ ∃ j, rms w m ≤ ratio w m j := by
  have he := rms_sq hw hm hn
  rw [sum_mul] at he
  have hs : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  have hr : 0 ≤ rms w m := Real.sqrt_nonneg _
  have ht : ∀ i, 0 ≤ ratio w m i := fun _ => Real.sqrt_nonneg _
  constructor
  · by_contra! h
    apply he.not_lt
    apply sum_lt_sum_of_nonempty hs
    intro i _
    rw [← ratio_sq hw hm i]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (h i) hr (by decide)) (hm.pos i)
  · by_contra! h
    apply he.not_gt
    apply sum_lt_sum_of_nonempty hs
    intro i _
    rw [← ratio_sq hw hm i]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (h i) (ht i) (by decide)) (hm.pos i)

lemma to_rms (hw : ∀ i, 0 ≤ w i) (hm : MassRange m) {C : ℝ}
    (h : ∀ i j, (ratio w m i-ratio w m j)^2 ≤ C) (i : Fin n) :
    (ratio w m i-rms w m)^2 ≤ C := by
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := rms_between hw hm (Nat.zero_lt_of_lt i.isLt)
  rcases le_total (rms w m) (ratio w m i) with he|he
  · exact (pow_le_pow_left₀ (sub_nonneg.mpr he) (sub_le_sub_left hj _) _).trans (h i j)
  · rw [sub_sq_comm]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr he) (sub_le_sub_right hk _) _).trans (h k i)

def deviation (w m : Fin n → ℝ) (i : Fin n) :=
  (√(w i) - √((∑ k, w k)*m i/(∑ k, m k)))^2

lemma deviation_eq (hw : ∀ i, 0 ≤ w i) (hm : MassRange m) (i : Fin n) :
    deviation w m i = m i * (ratio w m i-rms w m)^2 := by
  have hn : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
  have ht : 0 ≤ (∑ i, w i)/(∑ i, m i) :=
    div_nonneg hn (sum_nonneg fun i _ => (hm.pos i).le)
  have h₁ : √(w i) = ratio w m i * √(m i) := by
    rw [ratio,Real.sqrt_div (hw i),div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hm.pos i)).ne']
  have h₂ : √((∑ k, w k)*m i/(∑ k, m k)) = rms w m * √(m i) := by
    rw [mul_div_right_comm,Real.sqrt_mul ht,rms]
  rw [deviation,h₁,h₂,← sub_mul,mul_pow,Real.sq_sqrt (hm.pos i).le,mul_comm]

lemma weight_bound (hw : ∀ i, 0 ≤ w i) (hm : MassRange m) (hn : n ≤ 43) {E : ℝ}
    (i : Fin n) (h : (ratio w m i-rms w m)^2 ≤ 84*E) :
    ∑ k, w k ≤ 201*w i + 50568*E := by
  have ht : ∑ k, m k ≤ 301 := by
    have he := sum_le_sum (s := univ) (fun k _ => (hm k).2.le)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    linarith only [he,show (n:ℝ) ≤ 43 by exact_mod_cast hn]
  have h₁ := mul_le_mul_of_nonneg_right ht (sq_nonneg (rms w m))
  rw [rms_sq hw hm (Nat.zero_lt_of_lt i.isLt)] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (hm i).1.le (sq_nonneg (ratio w m i))
  rw [ratio_sq hw hm i] at h₂
  linarith only [h,h₁,h₂,hw i,sq_nonneg (rms w m - 2*ratio w m i)]

end WeightedHilbert.Profile
