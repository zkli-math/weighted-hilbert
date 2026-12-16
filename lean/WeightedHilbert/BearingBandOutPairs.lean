import WeightedHilbert.BearingBandOutBlocks
import WeightedHilbert.BearingBandOutKernel

/-!
# Estimating one pair outside a common block

Write q for the product of the two spacings divided by the squared
distance. The elementary inequality below uses q² at one chosen
observer. The observer is unmarked whenever possible, and otherwise
has the smaller spacing.
-/
noncomputable section
namespace WeightedHilbert.Bearing.Band.Out
open Finset Profile Strings
open scoped Classical ComplexConjugate

variable {n K : ℕ} {x y b : Fin n → ℝ} {i j : Fin n} {t : ℝ}

lemma young {v r s q : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (h : v^2 ≤ 4*r*s*q) (ht : 0 < t) :
    |v| ≤ t*(r+s) + r*q^2/t^3 := by
  have hv : t*|v| ≤ t^2*s+r*q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_abs]
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t),sq_nonneg (t^2*s-r*q)]
  apply (mul_le_mul_iff_right₀ ht).mp
  refine hv.trans ?_
  field_simp
  linarith only [mul_nonneg hr (sq_nonneg (q-t^2)),mul_nonneg hr (mul_nonneg hq (sq_nonneg t))]

lemma term_square (hx : StrictMono x) (hb : Admissible x b)
    (u : Fin n → ℂ) (K : ℕ) (i j : Fin n) :
    (term x u K i j)^2 ≤ 4 * Profile.sizeOf b u i * Profile.sizeOf b u j * Rate.kernel x b i j := by
  have hi := hb.pos i
  have hj := hb.pos j
  unfold term
  split
  next h =>
    have hd := sub_pos.mpr (hx h.1)
    have hm := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (conj (u i) * u j)) 2
    rw [sq_abs,norm_mul,Complex.norm_conj,mul_pow,Complex.sq_norm,Complex.sq_norm] at hm
    rw [div_pow,mul_pow]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (sq_nonneg (2:ℝ)))
      (sq_nonneg _)).trans_eq ?_
    rw [Rate.kernel,abs_sub_comm,sq_abs]
    unfold Profile.sizeOf mass
    field_simp
    ring
  next =>
    rw [zero_pow (by decide)]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (size_nonneg hb.pos u i))
      (size_nonneg hb.pos u j)) (Rate.kernel_nn hb i j)

def fee (x y b : Fin n → ℝ) (u : Fin n → ℂ) (i j : Fin n) :=
  free x b u i j + marked y b u i j

lemma fee_nn (hb : Admissible x b) (y : Fin n → ℝ) (u : Fin n → ℂ) (i j : Fin n) :
    0 ≤ fee x y b u i j := add_nonneg (free_nn hb u i j) (marked_nn hb.pos y u i j)

lemma oriented (hx : StrictMono x) (hb : Admissible x b) (hy : StrictMono y)
    (hc : ClosedGaps n y b) (u : Fin n → ℂ) (h : ¬ Same b i j) :
    Profile.sizeOf b u i * (Rate.kernel x b i j)^2 ≤ fee x y b u i j ∨
    Profile.sizeOf b u j * (Rate.kernel x b i j)^2 ≤ fee x y b u j i := by
  have eq : Rate.kernel x b i j = Rate.kernel x b j i := by
    rw [Rate.kernel,Rate.kernel,mul_comm (b i),abs_sub_comm]
  by_cases hi : ActiveBlock b i
  · by_cases hj : ActiveBlock b j
    · rcases le_total (b i) (b j) with hs|hs
      · exact Or.inl ((marked_pair hx hb hy hc u hj h hs).trans
          (le_add_of_nonneg_left (free_nn hb u i j)))
      · right
        rw [eq]
        exact (marked_pair hx hb hy hc u hi (fun e => h e.symm) hs).trans
          (le_add_of_nonneg_left (free_nn hb u j i))
    · right
      rw [eq,fee,free,if_neg hj]
      exact le_add_of_nonneg_right (marked_nn hb.pos y u j i)
  · left
    rw [fee,free,if_neg hi]
    exact le_add_of_nonneg_right (marked_nn hb.pos y u i j)

def near (K : ℕ) (i j : Fin n) := j.val ≤ i.val + K ∧ i.val ≤ j.val + K

def localCost (b : Fin n → ℝ) (u : Fin n → ℂ) (K : ℕ) (t : ℝ) (i j : Fin n) :=
  if near K i j then t * Profile.sizeOf b u i else 0

def cost (x y b : Fin n → ℝ) (u : Fin n → ℂ) (K : ℕ) (t : ℝ) (i j : Fin n) :=
  localCost b u K t i j + fee x y b u i j / t^3

lemma cost_nn (hb : Admissible x b) (y : Fin n → ℝ) (u : Fin n → ℂ) (K : ℕ)
    (ht : 0 < t) (i j : Fin n) : 0 ≤ cost x y b u K t i j := by
  refine add_nonneg ?_ (div_nonneg (fee_nn hb y u i j) (pow_pos ht _).le)
  unfold localCost
  split
  · exact mul_nonneg ht.le (size_nonneg hb.pos u i)
  · exact le_rfl

theorem pair_bound (hx : StrictMono x) (hb : Admissible x b)
    (hy : StrictMono y) (hc : ClosedGaps n y b) (u : Fin n → ℂ) (K : ℕ)
    (ht : 0 < t) (i j : Fin n) :
    |remainder x b u K i j| ≤ cost x y b u K t i j + cost x y b u K t j i := by
  have hzero : 0 ≤ cost x y b u K t i j + cost x y b u K t j i :=
    add_nonneg (cost_nn hb y u K ht i j) (cost_nn hb y u K ht j i)
  by_cases hs : Same b i j
  · rwa [remainder,if_pos hs,abs_zero]
  rw [remainder,if_neg hs]
  by_cases h : i < j ∧ j.val ≤ i.val + K
  · have h₁ : near K i j := ⟨h.2,by omega⟩
    have h₂ : near K j i := ⟨h₁.2,h₁.1⟩
    rw [cost,cost,localCost,localCost,if_pos h₁,if_pos h₂]
    have hp := (pow_pos ht 3).le
    have hi := size_nonneg hb.pos u i
    have hj := size_nonneg hb.pos u j
    have hq := Rate.kernel_nn hb i j
    have hv := term_square hx hb u K i j
    rcases oriented hx hb hy hc u hs with he|he
    · linarith only [young hi hj hq hv ht,div_le_div_of_nonneg_right he hp,
        div_nonneg (fee_nn hb y u j i) hp]
    · rw [mul_right_comm (4:ℝ) (Profile.sizeOf b u i)] at hv
      linarith only [young hj hi hq hv ht,div_le_div_of_nonneg_right he hp,
        div_nonneg (fee_nn hb y u i j) hp]
  · rwa [term,if_neg h,abs_zero]

end WeightedHilbert.Bearing.Band.Out
