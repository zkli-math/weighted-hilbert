import WeightedHilbert.StoppingFormula

/-!
# Propagation of the two local inequalities

Section 6.3. The summands of a suffix are in spatial order along the
ray. A site and those beyond it are estimated in units of the distance
from the starting point. The first step uses the starting spacing instead.
-/
noncomputable section
open Set
namespace WeightedHilbert.Stopping

variable {n : ℕ}

/-- A spatial suffix, also defined at the empty endpoint. -/
def suffix (a : Fin n → ℝ) (i : ℕ) : ℝ :=
  ∑ h, if i ≤ h.val then a h else 0

lemma suffix_end (a : Fin n → ℝ) : suffix a n = 0 := by
  unfold suffix
  rw [Finset.sum_ite_of_false (fun h _ => not_le.mpr h.isLt)]
  simp

lemma suffix_step (a : Fin n → ℝ) (i : Fin n) :
    suffix a i.val = a i + suffix a (i.val+1) := by
  unfold suffix
  conv_rhs => lhs; rw [← Fintype.sum_ite_eq i a]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rcases lt_trichotomy i h with hh|hh|hh
  · have hlt : i.val < h.val := hh
    rw [if_pos hlt.le, if_neg hh.ne, if_pos (show i.val + 1 ≤ h.val from hlt), zero_add]
  · subst h
    simp
  · have hlt : h.val < i.val := hh
    rw [if_neg (not_le.mpr hlt), if_neg hh.ne', if_neg (by omega : ¬ i.val+1 ≤ h.val), add_zero]

lemma w_ratio {p G d b : ℝ} (hp : p = b / G) (hG : 0 < G) (hd : 0 < d) (hb : 0 < b) :
    w p (G/(d+G)) = b/d / (1+b/d) := by
  have hden : 1 - (1-p) * (G/(d+G)) = (d+b)/(d+G) := by
    rw [hp]
    field_simp
    ring
  rw [w, hden, hp]
  field_simp

lemma saving_nonneg {s : Ray} {p y : ℝ} (hs : Good s p) (hy : 0 < y) :
    0 ≤ (1-y/(1+y)) * s.P (y/(1+y)) + s.ξ * ell p * (y/(1+y)) * (1-y/(1+y)) := by
  have hw : y/(1+y) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 1+y)).mpr (by linarith)⟩
  have h := sub_nonneg.mpr hw.2
  exact add_nonneg (mul_nonneg h (hs.P_pos _ hw).le)
    (mul_nonneg (mul_nonneg (mul_nonneg hs.ξ_nonneg (ell_nonneg hs.ratio)) hw.1) h)

lemma passing_add {s sb : Ray} {p q y tail : ℝ} (hs : Good s p) (hy : 0 < y)
    (ht : tail ≤ (1-y/(1+y)) * s.P (y/(1+y)) +
      s.ξ * ell p * (y/(1+y)) * (1-y/(1+y))) :
    passing s sb y p q + tail ≤ B s sb y q := by
  have he : 1/(1+y) = 1-y/(1+y) := by field_simp; ring
  rw [B, he]
  linarith [passing_with_saving hs sb q hy]

/-- Re-express the cost of the next suffix in units of the present distance. -/
lemma rescale_tail {s t tb : Ray} {p q d G b e tail : ℝ}
    (ht : Tail s t tb p q) (hd : 0 < d) (hG : 0 < G)
    (hb : 0 < b) (hbd : b ≤ d) (hp : p = b/G) (hq : q = e/G)
    (hnext : (d+G) * tail ≤ B t tb (e/(d+G)) q) :
    d * tail ≤ (1-b/d/(1+b/d)) * s.P (b/d/(1+b/d)) +
      s.ξ * ell p * (b/d/(1+b/d)) * (1-b/d/(1+b/d)) := by
  have hu : G/(d+G) ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity : 0 < d+G)).mpr (by linarith)⟩
  have hw := w_ratio hp hG hd hb
  have hhalf : w p (G/(d+G)) ≤ 1/2 := by
    rw [hw, div_le_iff₀ (by positivity : 0 < 1 + b/d)]
    linarith [(div_le_one hd).mpr hbd]
  have ht' := ht _ hu hhalf
  have hratio : q * (G / (d+G)) = e/(d+G) := by rw [hq]; field_simp
  rw [hw, hratio] at ht'
  refine le_trans ?_ ht'
  have he : d * tail = (1-G/(d+G)) * ((d+G) * tail) := by field_simp; ring
  rw [he]
  exact mul_le_mul_of_nonneg_left hnext (sub_nonneg.mpr hu.2.le)

def spatial (x b : Fin n → ℝ) (r l : Fin n → Ray) (p q : Fin n → ℝ)
    (j i : Fin n) : ℝ :=
  passing (r i) (l i) (b i / (x i - x j)) (p i) (q i) / (x i - x j)

lemma rightSum_suffix (x b : Fin n → ℝ) (r l : Fin n → Ray) (p q : Fin n → ℝ) (j : Fin n) :
    rightSum x b r l p q j = suffix (spatial x b r l p q j) (j.val+1) := by
  unfold rightSum suffix spatial
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : j < i
  · rw [if_pos h, if_pos (show j.val+1 ≤ i.val from h)]
  · rw [if_neg h, if_neg (show ¬j.val+1 ≤ i.val from h)]

variable {x b p q : Fin n → ℝ} {r l : Fin n → Ray} {c : ℝ}

theorem suffix_bound (hx : StrictMono x) (hb : Admissible x b)
    (ht : Tests x b c r l p q) (j i : Fin n) (hji : j < i) :
    (x i - x j) * suffix (spatial x b r l p q j) i.val ≤
      B (r i) (l i) (b i / (x i - x j)) (q i) := by
  have hd := sub_pos.mpr (hx hji)
  have hbd : b i ≤ x i - x j := by
    simpa only [abs_of_pos hd] using hb.sep i j hji.ne'
  have hy := div_pos (hb.pos i) hd
  rw [suffix_step, mul_add, spatial, mul_div_cancel₀ _ hd.ne']
  apply passing_add (ht.goodR i) hy
  by_cases h : i.val+1 < n
  · let t : Fin n := ⟨i.val+1,h⟩
    have hit : i < t := Nat.lt_succ_self _
    obtain ⟨hp, hq, _, htail, _⟩ := ht.next i t rfl
    have hG := sub_pos.mpr (hx hit)
    apply rescale_tail htail hd hG (hb.pos i) hbd hp hq
    rw [show x i - x j + (x t - x i) = x t - x j by ring]
    exact suffix_bound hx hb ht j t (hji.trans hit)
  · rw [show i.val+1=n by omega, suffix_end, mul_zero]
    exact saving_nonneg (ht.goodR i) hy
termination_by n - i.val
decreasing_by
  omega

theorem right_bound (hx : StrictMono x) (hb : Admissible x b)
    (ht : Tests x b c r l p q) (j : Fin n) :
    A (r j) (p j) + b j * rightSum x b r l p q j ≤ (r j).T := by
  rw [rightSum_suffix]
  by_cases h : j.val+1 < n
  · let t : Fin n := ⟨j.val+1,h⟩
    have hjt : j < t := Nat.lt_succ_self _
    obtain ⟨hp, hq, hfirst, _⟩ := ht.next j t rfl
    have hnext := suffix_bound hx hb ht j t hjt
    rw [← hq] at hnext
    have hmul := mul_le_mul_of_nonneg_left hnext (ht.goodR j).ratio.1.le
    rw [← mul_assoc, show p j * (x t - x j) = b j by
      rw [hp, div_mul_cancel₀ _ (sub_pos.mpr (hx hjt)).ne']] at hmul
    exact le_trans (add_le_add_left hmul _) hfirst
  · have he : j.val+1=n := by omega
    obtain ⟨hp, hend⟩ := ht.rightEnd j he
    rw [he, suffix_end, mul_zero, add_zero, hp]
    exact hend

end WeightedHilbert.Stopping
