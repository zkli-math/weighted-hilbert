import WeightedHilbert.ProfileBand

/-!
# Dependence of a conditional probability on its argument

Remove the nearest site. Each remaining distance is at least one half,
so even rather rough bounds on reciprocals suffice.
-/
noncomputable section
open Set Finset
namespace WeightedHilbert.Profile
open Strings Stopping Regular

def rest {n : ℕ} (m : Fin n → ℝ) (i : Fin n) (s : ℝ) :=
  1 + ∑ k ∈ univ.erase i, pole (grid n) m k (grid n i+s)

variable {n : ℕ} {i j : Fin n} {m : Fin n → ℝ} {s t p q δ : ℝ}

def MassRange (m : Fin n → ℝ) := ∀ i, 3 < m i ∧ m i < 7

lemma MassRange.pos (h : MassRange m) (k : Fin n) : 0 < m k :=
  lt_trans (by norm_num) (h k).1

lemma grid_apart (h : i < j) : grid n i + 1 ≤ grid n j := by
  have h' : i.val+1 ≤ j.val := h
  have hh : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h'
  unfold grid; linarith

lemma far (h : j ≠ i) (hs : s ∈ Icc (0:ℝ) (1/2)) :
    1/2 ≤ |grid n i+s-grid n j| := by
  rw [le_abs]
  rcases h.lt_or_gt with hj|hj
  · left; linarith only [grid_apart hj,hs.1]
  · right; linarith only [grid_apart hj,hs.2]

lemma rest_low (hm : MassRange m) (i : Fin n) (s : ℝ) :
    1 ≤ rest m i s := by
  refine le_add_of_nonneg_right (sum_nonneg fun k _ => ?_)
  exact div_nonneg (hm.pos _).le (sq_nonneg _)

lemma rest_high (hm : MassRange m) (hn : n ≤ 55)
    (i : Fin n) (hs : s ∈ Icc (0:ℝ) (1/2)) :
    rest m i s ≤ 1541 := by
  have h (k) (hk : k ∈ univ.erase i) : pole (grid n) m k (grid n i+s) ≤ 28 := by
    have h₁ := far (mem_erase.mp hk).1 hs
    have h₂ : 1/4 ≤ (grid n i+s-grid n k)^2 := by
      rw [← sq_abs]; nlinarith only [h₁]
    rw [pole,div_le_iff₀ (by linarith only [h₂] : 0 < (grid n i+s-grid n k)^2)]
    linarith only [h₂,(hm k).2]
  have hc : ((univ.erase i).card:ℝ) ≤ 55 := by
    exact_mod_cast (card_erase_le.trans ((show (univ : Finset (Fin n)).card = n by simp).le.trans hn))
  have ht := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at ht
  unfold rest; linarith only [ht,hc]

lemma inv_variation {x y : ℝ} (hx : 1/2 ≤ |x|) (hy : 1/2 ≤ |y|) :
    |1/x^2 - 1/y^2| ≤ 16 * |x-y| := by
  have hu : 0 < |x| := lt_of_lt_of_le (by norm_num) hx
  have hv : 0 < |y| := lt_of_lt_of_le (by norm_num) hy
  have h₁ : |1/x| ≤ 2 := by rw [abs_div,abs_one,div_le_iff₀ hu]; linarith
  have h₂ : |1/y| ≤ 2 := by rw [abs_div,abs_one,div_le_iff₀ hv]; linarith
  have h₃ : |1/x - 1/y| ≤ 4*|x-y| := by
    rw [div_sub_div _ _ (abs_pos.mp hu) (abs_pos.mp hv),one_mul,mul_one,
      abs_div,abs_mul,abs_sub_comm y x,div_le_iff₀ (mul_pos hu hv)]
    have hp : (1:ℝ) ≤ 4*(|x| * |y|) := by
      have h := mul_le_mul hx hy (by norm_num) hu.le
      linarith
    nlinarith only [mul_le_mul_of_nonneg_right hp (abs_nonneg (x-y))]
  rw [show 1/x^2 - 1/y^2 = (1/x + 1/y) * (1/x - 1/y) by ring,abs_mul]
  exact (mul_le_mul ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃
    (abs_nonneg _) (by norm_num)).trans_eq (by ring)

lemma rest_change (hm : MassRange m) (hn : n ≤ 55) (i : Fin n)
    (hs : s ∈ Icc (0:ℝ) (1/2)) (ht : t ∈ Icc (0:ℝ) (1/2)) :
    |rest m i s - rest m i t| ≤ 6200 * |s-t| := by
  have hc : ((univ.erase i).card:ℝ) ≤ 55 := by
    exact_mod_cast (card_erase_le.trans ((show (univ : Finset (Fin n)).card = n by simp).le.trans hn))
  unfold rest
  rw [add_sub_add_left_eq_sub,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => 112 * |s-t|) ?_).trans ?_
  · intro k hk
    have hi := (mem_erase.mp hk).1
    have h := inv_variation (far hi hs) (far hi ht)
    rw [sub_sub_sub_cancel_right,add_sub_add_left_eq_sub] at h
    rw [pole,pole,div_eq_mul_one_div (m k),div_eq_mul_one_div (m k),← mul_sub,abs_mul,
      abs_of_pos (hm.pos k)]
    exact (mul_le_mul (hm k).2.le h (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  · rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans
      (by linarith only [abs_nonneg (s-t)])

end WeightedHilbert.Profile
