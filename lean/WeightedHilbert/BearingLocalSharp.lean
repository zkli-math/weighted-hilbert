import WeightedHilbert.BearingLocalLimit
import WeightedHilbert.RateLower
import WeightedHilbert.FiniteMaximum

/-!
# How many diagonals must be summed to get a nonnegative result?

The power four in the logarithmic bound is best possible. One direction
uses the sign of the two model sums. The converse uses finite maximizers,
oriented to give the positive sign.
-/
noncomputable section
open Finset ComplexConjugate Real
open scoped Classical
namespace WeightedHilbert.Bearing.Band.Local
open Rate

variable {n K m : ℕ} {x b : Fin n → ℝ} {a μ : ℝ} {f : Tab.Data.Files}

def Obstruction (μ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ {n K : ℕ} {x b : Fin n → ℝ},
    1 ≤ K → 2 ≤ n → StrictMono x → Nearest x b → ∀ u : Fin n → ℂ,
     0 ≤ partialSum x u K → c * W b u ≤ (lengthLog K)^4 * defect x b u μ

lemma below (hc : Crossing a μ) (hk : 1 ≤ K) (hb : ∀ i, 0 < b i) (u : Fin n → ℂ) :
    blockWeight 42 b u * value 42 a K + blockWeight 43 b u * value 43 a K ≤
      -0.042 * (W b u - outside b u) := by
  have hp (k) : 0 ≤ blockWeight k b u := by
    apply sum_nonneg
    intro i _
    split_ifs
    · exact Profile.size_nonneg hb _ _
    exact le_rfl
  rw [split_weight hb,add_sub_cancel_right,mul_comm (-0.042),add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (negative_sums hc (Or.inl rfl) hk).2.le (hp _))
    (mul_le_mul_of_nonneg_left (negative_sums hc (Or.inr rfl) hk).2.le (hp _))

theorem obstruction_of_checks (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (hc : Crossing a μ) : Obstruction μ := by
  obtain ⟨C,hC,h⟩ := estimate_of_checks hr ht hc
  let t := min 1 (0.02/C)
  have hp : 0 < t := by unfold t; positivity
  have ho : t ≤ 1 := min_le_left _ _
  have hs : t*C ≤ 0.02 := (le_div_iff₀ hC).mp (min_le_right _ _)
  refine ⟨0.02/(C/t^7+10^8),by positivity,?_⟩
  intro n K x b hk hn hx hb u hu
  have hh := Polar.setup hr ht hc hn hx hb
  have hw := W_nonneg hb.toAdmissible u
  have hd := le_mul_of_one_le_left (hh.defect_nn u)
    (one_le_pow₀ (length_le hk) (n := 4))
  have hf := (abs_le.mp (h hk hn hx hb u t hp ho)).2
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  simp only [div_eq_mul_inv] at hf ⊢
  linarith only [hf, below hc hk hb.pos u,hh.outside_le u,hu,
    mul_le_mul_of_nonneg_right hs hw,hw,hd,hh.defect_nn u]

lemma oriented (hn : 2 ≤ n) :
    ∃ (x b : Fin n → ℝ) (u : Fin n → ℂ), StrictMono x ∧ Nearest x b ∧
      u ≠ 0 ∧ 0 ≤ partialSum x u n ∧ H x u / W b u = finiteConstant n := by
  obtain ⟨x,b,u,hx,hb,hu,he⟩ := (FixedSize.maximum hn).1
  rw [norm_hilbertSum] at he
  rcases le_total 0 (H x u) with h|h
  · rw [abs_of_nonneg h] at he
    exact ⟨x,b,u,hx,hb,hu,by rwa [Window.full],he⟩
  rw [abs_of_nonpos h] at he
  refine ⟨x,b,fun i => conj (u i),hx,hb,?_,?_,?_⟩
  · intro hz
    apply hu
    ext i
    simpa using congrFun hz i
  · rw [Window.full,H_conj]
    exact neg_nonneg.mpr h
  rwa [H_conj,W,mass_conj]

lemma log_upper (hn : 2 ≤ n) : lengthLog n ≤ 4*Real.log n := by
  have hp : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hh := Real.log_le_log (by norm_num) hp
  rw [lengthLog,Real.log_mul (by norm_num) (by positivity)]
  linarith only [Real.log_two_gt_d9,hh]

/-- The examples establishing sharpness of the exponent do not need
either of the two large finite verifications. -/
theorem sharp :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 2 ≤ K →
      ∃ (x b : Fin K → ℝ) (u : Fin K → ℂ), StrictMono x ∧ Nearest x b ∧ u ≠ 0 ∧
      0 ≤ partialSum x u K ∧
      (lengthLog K)^4 * defect x b u answer ≤ C * W b u := by
  obtain ⟨C,hC,h⟩ := finite_lower
  refine ⟨4^4*C,by positivity,?_⟩
  intro K hk
  obtain ⟨x,b,u,hx,hb,hu,hs,he⟩ := oriented hk
  refine ⟨x,b,u,hx,hb,hu,hs,?_⟩
  have hw := W_pos hb.toAdmissible hu
  have hl : 0 < Real.log K := Real.log_pos (by exact_mod_cast hk)
  have hd : defect x b u answer ≤ C / (Real.log K)^4 * W b u := by
    have ha := (h K hk)
    rw [← he] at ha
    have hm := mul_le_mul_of_nonneg_right ha hw.le
    rwa [sub_mul,div_mul_cancel₀ _ hw.ne'] at hm
  have hp : 0 ≤ lengthLog K := zero_le_one.trans (length_le (by omega))
  refine (mul_le_mul_of_nonneg_left hd (pow_nonneg hp _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp (log_upper hk) 4)
    (by positivity : 0 ≤ C / (Real.log K)^4 * W b u)).trans_eq ?_
  rw [mul_pow]
  field_simp

end WeightedHilbert.Bearing.Band.Local
