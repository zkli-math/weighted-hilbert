import WeightedHilbert.RateTravelDef
import WeightedHilbert.RateTravelAssignments

/-!
# Comparison with every site of the receiving string

An observer at index distance at least 43 is outside the marked string.
The first site encountered has no greater distance to that observer, and
the internal spacing ratios give a uniform bound for the remaining sites.
Each entry can be used at most 43 times for a fixed observer.
-/
noncomputable section
namespace WeightedHilbert.RateTravel
open Strings Finset
open scoped Classical

variable {n : ℕ} {x b : Fin n → ℝ} {i j a l r : Fin n} {δ : ℝ}

theorem ratios_inside {j : Fin n} (h : CloseInside b l r)
    (hl : l ≤ i) (hr : j ≤ r) (hij : i ≤ j) :
    b j ≤ (16/15:ℝ)^(j.val-i.val) * b i ∧ b i ≤ (16/15:ℝ)^(j.val-i.val) * b j := by
  rcases hij.eq_or_lt with e|e
  · subst j; simp
  let k : Fin n := ⟨j.val-1,by omega⟩
  have hk : k.val+1 = j.val := by dsimp [k]; omega
  have hh := h k j (by omega) hk hr
  have h₁ : b j ≤ 16/15 * b k := by
    have hs := (mul_le_mul_of_nonneg_left (le_max_right (b k) (b j)) eta_pos.le).trans
      (hh.le.trans (min_le_left _ _))
    unfold η at hs
    linarith only [hs]
  have h₂ : b k ≤ 16/15 * b j := by
    have hs := (mul_le_mul_of_nonneg_left (le_max_left (b k) (b j)) eta_pos.le).trans
      (hh.le.trans (min_le_right _ _))
    unfold η at hs
    linarith only [hs]
  obtain ⟨h₃,h₄⟩ := ratios_inside (j := k) h hl (by omega) (by omega)
  rw [show j.val-i.val = (k.val-i.val)+1 by omega, pow_succ]
  constructor
  · exact h₁.trans ((mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 16/15)).trans_eq
      (by ring))
  · exact h₄.trans ((mul_le_mul_of_nonneg_left h₂
      (by positivity : (0:ℝ) ≤ (16/15:ℝ)^(k.val-i.val))).trans_eq (by ring))
termination_by j.val
decreasing_by omega

def stretch : ℝ := (16/15:ℝ)^42

lemma stretch_pos : 0 < stretch := by unfold stretch; positivity

/-- The possible sites paid for by the entrance at a as viewed from j. -/
def covered (j a i : Fin n) :=
  if j < a then a ≤ i ∧ i.val < a.val + 43 else i ≤ a ∧ a.val < i.val + 43

lemma covered_card (j a : Fin n) : (univ.filter (covered j a)).card ≤ 43 := by
  refine (card_le_card_of_injOn (s := univ.filter (covered j a)) (t := range 43)
    (fun i => if j < a then i.val - a.val else a.val - i.val) ?_ ?_).trans
    (by rw [card_range])
  · intro i hi
    have h := (mem_filter.mp hi).2
    change _ ∈ range 43
    rw [mem_range]
    dsimp only
    unfold covered at h
    split_ifs at h ⊢ <;> omega
  · intro i hi k hk h
    have hi' := (mem_filter.mp hi).2
    have hk' := (mem_filter.mp hk).2
    unfold covered at hi' hk'
    dsimp only at h
    split_ifs at hi' hk' h <;> omega

lemma cost_nonneg (hb : ∀ i, 0 < b i) (hδ : 0 ≤ δ) (x : Fin n → ℝ) (j a : Fin n) :
    0 ≤ cost x b (entranceR b δ) (entranceL b δ) j a := by
  have ha := hb a
  unfold cost entranceR entranceL
  split_ifs <;> positivity

theorem entrance_exists (hx : StrictMono x) (hb : ∀ i, 0 < b i)
    (h : ActiveBlock b i) (hfar : j.val + 43 ≤ i.val ∨ i.val + 43 ≤ j.val) (δ : ℝ) :
    ∃ a, covered j a i ∧ b i ≤ stretch * b a ∧
      0 < |x a-x j| ∧ |x a-x j| ≤ |x i-x j| ∧
      cost x b (entranceR b δ) (entranceL b δ) j a = δ * b a ^ 3 / |x a-x j|^4 := by
  obtain ⟨m,hm,l,r,h₁,h₂,hl,hr,hc,hL,hR,hins⟩ := h
  rcases hfar with hfar|hfar
  · have hj : j < l := by omega
    have ha : ActiveBlock b l := ⟨m,hm,l,r,h₁,h₂,le_rfl,hl.trans hr,hc,hL,hR,hins⟩
    have hd := sub_pos.mpr (hx hj)
    refine ⟨l,?_,?_,by rwa [abs_of_pos hd],?_,?_⟩
    · rw [covered,if_pos hj]
      exact ⟨hl,by omega⟩
    · exact (ratios_inside hins (i := l) le_rfl hr hl).1.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16/15)
          (show i.val - l.val ≤ 42 by omega)) (hb l).le)
    · rw [abs_of_pos hd,abs_of_pos (sub_pos.mpr (hx (hj.trans_le hl)))]
      exact sub_le_sub_right (hx.monotone hl) _
    · rw [cost,if_pos hj,entranceR,if_pos ⟨hL,ha⟩]
  · have hj : r < j := by omega
    have ha : ActiveBlock b r := ⟨m,hm,l,r,h₁,h₂,hl.trans hr,le_rfl,hc,hL,hR,hins⟩
    have hd := sub_pos.mpr (hx hj)
    refine ⟨r,?_,?_,by rwa [abs_sub_comm,abs_of_pos hd],?_,?_⟩
    · rw [covered,if_neg hj.not_gt]
      exact ⟨hr,by omega⟩
    · exact (ratios_inside hins (j := r) hl le_rfl hr).2.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16/15)
          (show r.val - i.val ≤ 42 by omega)) (hb r).le)
    · rw [abs_sub_comm (x r),abs_sub_comm (x i),abs_of_pos hd,
        abs_of_pos (sub_pos.mpr (hx (hr.trans_lt hj)))]
      exact sub_le_sub_left (hx.monotone hr) _
    · rw [cost,if_neg hj.not_gt,if_pos hj,entranceL,if_pos ⟨hR,ha⟩]

def pair (x b : Fin n → ℝ) (u : Fin n → ℂ) (j i : Fin n) :=
  if ActiveBlock b i then
    if j.val + 43 ≤ i.val ∨ i.val + 43 ≤ j.val then
      Profile.sizeOf b u j * b j * b i ^ 3 / |x i-x j|^4
    else 0
  else 0

lemma travel_eq (x b : Fin n → ℝ) (u : Fin n → ℂ) :
    travel x b u = ∑ j, ∑ i, pair x b u j i := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : ActiveBlock b i <;> simp only [pair,h,if_true,if_false,sum_const_zero]

private theorem pair_le (hx : StrictMono x) (hb : ∀ i, 0 < b i) (hδ : 0 ≤ δ)
    (u : Fin n → ℂ) (j i : Fin n) :
    δ * pair x b u j i ≤ stretch^3 * mass u j *
      ∑ a, if covered j a i then cost x b (entranceR b δ) (entranceL b δ) j a else 0 := by
  have hm := mass_nonneg u j
  have hp := stretch_pos
  have hn (a : Fin n) (_ : a ∈ univ) :
      0 ≤ if covered j a i then cost x b (entranceR b δ) (entranceL b δ) j a else 0 := by
    split
    · exact cost_nonneg hb hδ x j a
    · exact le_rfl
  have ht := mul_nonneg (show 0 ≤ stretch^3 * mass u j by positivity)
    (sum_nonneg (s := univ) hn)
  unfold pair
  split_ifs with ha hf
  · obtain ⟨a,hc,hb',hpos,hd,he⟩ := entrance_exists hx hb ha hf δ
    have ht' := single_le_sum hn (mem_univ a)
    rw [if_pos hc,he] at ht'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht' (by positivity))
    rw [Profile.sizeOf,div_mul_cancel₀ _ (hb j).ne',← mul_div_assoc,← mul_div_assoc]
    have hu := hb a
    apply div_le_div₀ (by positivity) _ (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hd _)
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb i).le hb' 3) hm) hδ).trans_eq (by ring)
  · rw [mul_zero]; exact ht
  · rw [mul_zero]; exact ht

private lemma count_sum (j : Fin n) {f : Fin n → ℝ} (hf : ∀ a, 0 ≤ f a) :
    (∑ i, ∑ a, if covered j a i then f a else 0) ≤ 43 * ∑ a, f a := by
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast covered_card j a) (hf a)

theorem travel_le (hx : StrictMono x) (hb : ∀ i, 0 < b i) (hδ : 0 ≤ δ) (u : Fin n → ℂ) :
    δ * travel x b u ≤ (43 * stretch^3) *
      ∑ j, mass u j * ∑ i, cost x b (entranceR b δ) (entranceL b δ) j i := by
  rw [travel_eq, mul_sum, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum]
  refine (sum_le_sum fun i _ => pair_le hx hb hδ u j i).trans ?_
  rw [← mul_sum]
  have hp := stretch_pos
  have hm := mass_nonneg u j
  exact (mul_le_mul_of_nonneg_left (count_sum j (cost_nonneg hb hδ x j))
    (show 0 ≤ stretch^3 * mass u j by positivity)).trans_eq (by ring)

end WeightedHilbert.RateTravel
