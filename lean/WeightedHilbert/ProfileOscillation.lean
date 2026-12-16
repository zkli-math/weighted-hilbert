import WeightedHilbert.ProfileNeighbors

/-!
# Oscillation on a block

Cauchy--Schwarz and telescoping bound the square of the oscillation
by 42 times the sum of squared differences on the block. Each site
contributes at most twice to the latter sum.
-/
noncomputable section
open Finset
namespace WeightedHilbert.Profile

variable {k : ℕ} {s c : Fin (k+1) → ℝ}

lemma variation (hc : ∀ i, 0 ≤ c i)
    (he : ∀ i j, i.val+1 = j.val → (s i-s j)^2 ≤ c i+c j) :
    ∑ i : Fin k, (s i.castSucc-s i.succ)^2 ≤ 2*∑ i, c i := by
  have ht := sum_le_sum (s := univ) (fun i _ => he (Fin.castSucc i) i.succ rfl)
  rw [sum_add_distrib] at ht
  linarith only [ht,Fin.sum_univ_castSucc c,Fin.sum_univ_succ c,hc 0,hc (Fin.last k)]

lemma telescope (g : Fin (k+1) → ℝ) :
    (g 0-g (Fin.last k))^2 ≤ (k:ℝ)*∑ i : Fin k, (g i.castSucc-g i.succ)^2 := by
  have ht : (∑ i : Fin k, (g i.castSucc-g i.succ)) = g 0-g (Fin.last k) := by
    rw [sum_sub_distrib]
    linarith only [Fin.sum_univ_castSucc g,Fin.sum_univ_succ g]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin k => (1:ℝ))
    (fun i => g i.castSucc-g i.succ)
  simpa only [one_mul,ht,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using h

lemma segment {i j : Fin (k+1)} (h : i ≤ j) :
    (s i-s j)^2 ≤ (k:ℝ)*∑ z : Fin k, (s z.castSucc-s z.succ)^2 := by
  let g (z : Fin (k+1)) := s (max i (min z j))
  have hh := telescope g
  have hi : g 0 = s i := by simp [g]
  have hj : g (Fin.last k) = s j := by
    dsimp [g]
    rw [min_eq_right (Fin.le_last _),max_eq_right h]
  rw [hi,hj] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by positivity))
  dsimp [g]
  have hz : z.castSucc.val+1 = z.succ.val := rfl
  by_cases hl : z.castSucc < i
  · rw [max_eq_left ((min_le_left _ _).trans hl.le),
      max_eq_left ((min_le_left _ _).trans (show z.succ ≤ i by omega)),sub_self,zero_pow (by decide)]
    exact sq_nonneg _
  by_cases hr : j < z.succ
  · rw [min_eq_right hr.le,min_eq_right (show j ≤ z.castSucc by omega),sub_self,zero_pow (by decide)]
    exact sq_nonneg _
  rw [min_eq_left (show z.castSucc ≤ j by omega),min_eq_left (not_lt.mp hr),
    max_eq_right (not_lt.mp hl),max_eq_right (show i ≤ z.succ by omega)]

theorem oscillation {n : ℕ} (hn : n ≤ 43) {f e : Fin n → ℝ} (hc : ∀ i, 0 ≤ e i)
    (he : ∀ i j, i.val+1 = j.val → (f i-f j)^2 ≤ e i+e j) (i j : Fin n) :
    (f i-f j)^2 ≤ 84*∑ z, e z := by
  cases n with
  | zero => exact i.elim0
  | succ k =>
    have hh : (f i-f j)^2 ≤ (k:ℝ)*∑ z : Fin k, (f z.castSucc-f z.succ)^2 := by
      rcases le_total i j with h|h
      · exact segment h
      · rw [sub_sq_comm]; exact segment h
    have hk : (k:ℝ) ≤ 42 := by exact_mod_cast (show k ≤ 42 by omega)
    refine hh.trans ((mul_le_mul hk (variation hc he) (sum_nonneg fun _ _ => sq_nonneg _)
      (by norm_num)).trans ?_)
    exact le_of_eq (by ring)

end WeightedHilbert.Profile
