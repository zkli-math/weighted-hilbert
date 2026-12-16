import WeightedHilbert.GapLoss

/-!
# Accounting for the improvement on both sides of a point

All quantities except T are left unchanged. The rays in a regular pair
with an expensive end will use the saving on that pair. A site with the
ordinary allowance already has enough room for the two possible losses.
-/
noncomputable section
open Set
namespace WeightedHilbert.Gap
open Strings Stopping
open scoped Classical

variable {n : ℕ} {x b : Fin n → ℝ} {i j : Fin n} {r l : Fin n → Ray} {a : ℝ}

def discount (s t : Ray) (δ : ℝ) : ℝ := if Modest s t then 0 else 1/1000000 * δ

def debit (s : Ray) (d : ℝ) : Ray := {s with T := s.T-d}

theorem discount_bounds (s t : Ray) {δ : ℝ} (h : 0 ≤ δ) :
    0 ≤ discount s t δ ∧ discount s t δ ≤ 1/1000000 * δ := by
  unfold discount
  split <;> constructor <;> first | exact le_rfl | positivity

theorem discount_zero (s t : Ray) : discount s t 0 = 0 := by simp [discount]

def newR (x b : Fin n → ℝ) (r l : Fin n → Ray) (i : Fin n) :=
  debit (r i) (discount (r i) (l i) (right x b i))

def newL (x b : Fin n → ℝ) (r l : Fin n → Ray) (i : Fin n) :=
  debit (l i) (discount (r i) (l i) (left x b i))

theorem good_debit {s : Ray} {p : ℝ} (h : Good s p) (d : ℝ) : Good (debit s d) p :=
  ⟨h.ratio,h.R_nonneg,h.k_pos,h.P_pos,h.K_int,h.R_meas,h.A_int,h.ξ_nonneg,h.ξ_bound⟩

theorem budget (hx : StrictMono x) (hb : Admissible x b) (i : Fin n) {c : ℝ}
    (hc : (r i).T + (l i).T ≤ 2*Real.pi*c) :
    (newR x b r l i).T + (newL x b r l i).T ≤ 2*Real.pi*c := by
  have ha := (discount_bounds (r i) (l i) (right_range hx hb i).1).1
  have hd := (discount_bounds (r i) (l i) (left_range hx hb i).1).1
  simp only [newR,newL,debit]
  linarith only [ha,hd,hc]

def rate (x b : Fin n → ℝ) (a : ℝ) (i : Fin n) : ℝ :=
  (envelope a + siteLevel b a i)/2 - 1/1000000 * (right x b i + left x b i)/(2*Real.pi)

private lemma spare (h : TestPoint a) :
    2 * (1/1000000 : ℝ) * (1/16) ≤ Real.pi * (envelope a - tabLevel) := by
  have hgap : (49:ℝ)/10^9 ≤ envelope a - tabLevel := by
    have h₁ := (h.digits 42 (Or.inl rfl)).1
    have h₂ : curve 42 a ≤ envelope a := le_max_left _ _
    norm_num [Pencil.L] at h₁
    unfold tabLevel
    linarith
  have hp : (3:ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d4]
  have hh := mul_le_mul hp hgap (by norm_num) Real.pi_pos.le
  linarith only [hh]

theorem budget_rate (hx : StrictMono x) (hb : Admissible x b)
    (ha : TestPoint a) (i : Fin n)
    (he : (r i).T + (l i).T ≤ 2*Real.pi*envelope a)
    (hc : (r i).T + (l i).T ≤ 2*Real.pi*siteLevel b a i) :
    (newR x b r l i).T + (newL x b r l i).T ≤ 2*Real.pi*rate x b a i := by
  have hp : 2*Real.pi ≠ 0 := by positivity
  rw [rate,mul_sub,mul_div_cancel₀ _ hp]
  simp only [newR,newL,debit,discount]
  split
  · rename_i h
    unfold Modest at h
    have h₁ := mul_le_mul_of_nonneg_left (min_site ha b i) Real.pi_pos.le
    linarith only [h,h₁,spare ha,(right_range hx hb i).2,(left_range hx hb i).2]
  · linarith only [he,hc]

end WeightedHilbert.Gap
