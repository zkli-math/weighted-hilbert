import WeightedHilbert.RateWindow

/-!
# A one-dimensional packing estimate

Let p_i be in [0,1] and z_i in [-1,1]. Assume the square
of every distance apart from the 42 neighboring indices in
each direction is at least the product of the corresponding p's.
On each dyadic range of p the sum is bounded. For the final range
use only the number of sites.
-/
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace WeightedHilbert.Rate
open Strings Stopping Regular Gap
variable {n m : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {a μ : ℝ} {f : Tab.Data.Files}

variable {s : Finset (Fin n)} {t : ℝ} {z p : Fin n → ℝ}

lemma bins {v w : ℝ} (ht : 0 < t) (h : -1 ≤ v) (h' : -1 ≤ w)
    (he : ⌊(v+1)/t⌋₊ = ⌊(w+1)/t⌋₊) : |v-w| < t := by
  have hf := Nat.floor_le (div_nonneg (show 0 ≤ v+1 by linarith) ht.le)
  have hg := Nat.floor_le (div_nonneg (show 0 ≤ w+1 by linarith) ht.le)
  have ha := Nat.lt_floor_add_one ((v+1)/t)
  have hb := Nat.lt_floor_add_one ((w+1)/t)
  rw [he] at hf ha
  rw [le_div_iff₀ ht] at hf hg
  rw [div_lt_iff₀ ht] at ha hb
  exact abs_lt.mpr ⟨by linarith only [hf,hb],by linarith only [hg,ha]⟩

lemma separated_count (ht : 0 < t)
    (hz : ∀ i ∈ s, |z i| ≤ 1)
    (h : ∀ i ∈ s, ∀ j ∈ s, apart i j → t ≤ |z i-z j|) :
    (s.card:ℝ) * t ≤ 43 * (2+t) := by
  let f := fun i : Fin n => (⌊(z i+1)/t⌋₊, i.val % 43)
  have hc : s.card ≤ ((range (⌊2/t⌋₊ + 1)) ×ˢ range 43).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro i hi
      simp only [f,mem_coe,mem_product,mem_range,Nat.lt_succ_iff]
      refine ⟨Nat.floor_mono (div_le_div_of_nonneg_right ?_ ht.le),by omega⟩
      linarith only [(abs_le.mp (hz i hi)).2]
    · intro i hi j hj he
      have hq := bins ht (abs_le.mp (hz i hi)).1 (abs_le.mp (hz j hj)).1 (congrArg Prod.fst he)
      have hd : ¬apart i j := fun h' => (h i hi j hj h').not_gt hq
      have hm : i.val % 43 = j.val % 43 := congrArg Prod.snd he
      unfold apart at hd
      omega
  rw [card_product,card_range,card_range] at hc
  have hc' : (s.card:ℝ) ≤ ((⌊2/t⌋₊:ℝ)+1)*43 := by exact_mod_cast hc
  have hp := Nat.floor_le (show 0 ≤ (2:ℝ)/t by positivity)
  rw [le_div_iff₀ ht] at hp
  linarith only [hp,mul_le_mul_of_nonneg_right hc' ht.le]

lemma level_sum (ht : 0 < t) (ht' : t ≤ 1) (hz : ∀ i ∈ s, |z i| ≤ 1)
    (hp : ∀ i ∈ s, t ≤ p i ∧ p i ≤ 2*t)
    (h : ∀ i ∈ s, ∀ j ∈ s, apart i j → p i * p j ≤ (z i-z j)^2) :
    ∑ i ∈ s, p i ≤ 258 := by
  have hd (i) (hi : i ∈ s) (j) (hj : j ∈ s) (he : apart i j) : t ≤ |z i-z j| := by
    have h₁ := (hp i hi).1
    have h₂ := (hp j hj).1
    have h₃ := (mul_le_mul h₁ h₂ ht.le (ht.le.trans h₁)).trans (h i hi j hj he)
    nlinarith only [ht,h₃,sq_abs (z i-z j),abs_nonneg (z i-z j)]
  have he := separated_count ht hz hd
  have hf := sum_le_sum (s := s) (fun i hi => (hp i hi).2)
  rw [sum_const,nsmul_eq_mul] at hf
  linarith only [he,hf,ht']

lemma dyadic_sum (hz : ∀ i ∈ s, |z i| ≤ 1)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1)
    (h : ∀ i ∈ s, ∀ j ∈ s, apart i j → p i * p j ≤ (z i-z j)^2)
    (m : ℕ) :
    ∑ i ∈ s, p i ≤ 258 * m + ∑ i ∈ s with p i ≤ 1/(2:ℝ)^m, p i := by
  induction m with
  | zero =>
    rw [pow_zero,div_one,filter_true_of_mem (fun i hi => (hp i hi).2)]
    simp
  | succ m ih =>
    let S := s.filter fun i => p i ≤ 1/(2:ℝ)^m
    let t := 1 / (2:ℝ)^(m+1)
    let A := S.filter fun i => ¬p i ≤ t
    have ht : 0 < t := by unfold t; positivity
    have ht' : t ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (one_le_pow₀ (by norm_num)) |>.trans (by norm_num)
    have he : 1/(2:ℝ)^m = 2 * t := by unfold t; rw [pow_succ]; ring
    have ha : A ⊆ s := (filter_subset _ _).trans (filter_subset _ _)
    have hb : ∑ i ∈ A, p i ≤ 258 := by
      refine level_sum ht ht' (fun i hi => hz i (ha hi)) ?_
        (fun i hi j hj => h i (ha hi) j (ha hj))
      intro i hi
      obtain ⟨hi,h'⟩ := mem_filter.mp hi
      exact ⟨(lt_of_not_ge h').le, ((mem_filter.mp hi).2).trans_eq he⟩
    have heq := sum_filter_add_sum_filter_not S (fun i => p i ≤ t) p
    have hfil : S.filter (fun i => p i ≤ t) = s.filter (fun i => p i ≤ t) := by
      ext i
      simp only [S,mem_filter]
      exact ⟨fun hh => ⟨hh.1.1,hh.2⟩,fun hh =>
        ⟨⟨hh.1,hh.2.trans (by linarith only [he,ht])⟩,hh.2⟩⟩
    rw [hfil] at heq
    push_cast
    change ∑ i ∈ s, p i ≤ 258 * ((m:ℝ)+1) + ∑ i ∈ s with p i ≤ t, p i
    change ∑ i ∈ s, p i ≤ 258 * m + ∑ i ∈ S, p i at ih
    change (∑ i ∈ s with p i ≤ t, p i) + (∑ i ∈ A, p i) = ∑ i ∈ S, p i at heq
    linarith only [hb,heq,ih]

theorem sum_separated {N : ℕ} (hn : n ≤ N) (hN : 2 ≤ N) (hz : ∀ i ∈ s, |z i| ≤ 1)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1)
    (h : ∀ i ∈ s, ∀ j ∈ s, apart i j → p i * p j ≤ (z i-z j)^2) :
    ∑ i ∈ s, p i ≤ (517/Real.log 2) * Real.log N := by
  let q := Real.log N / Real.log 2
  let l := ⌈q⌉₊
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn' := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) hN'
  have hq : 1 ≤ q := (one_le_div h₂).mpr (Real.log_le_log (by norm_num) hN')
  have hn₂ : (N:ℝ) ≤ 2^l := by
    rw [← Real.log_le_log_iff hn' (by positivity),Real.log_pow]
    exact (div_le_iff₀ h₂).mp (Nat.le_ceil q)
  have ht : (∑ i ∈ s with p i ≤ 1/(2:ℝ)^l, p i) ≤ 1 := by
    let S := s.filter fun i => p i ≤ 1/(2:ℝ)^l
    have hc : S.card ≤ N := (card_le_univ S).trans (by simpa using hn)
    refine (sum_le_sum (s := S) (fun i hi => (mem_filter.mp hi).2)).trans ?_
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact le_trans (by exact_mod_cast hc) hn₂
  have hceil : (l:ℝ) < q+1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ q)
  rw [show 517/Real.log 2 * Real.log N = 517 * q by unfold q; ring]
  linarith only [hq,hceil,ht,dyadic_sum hz hp h l]

end WeightedHilbert.Rate
