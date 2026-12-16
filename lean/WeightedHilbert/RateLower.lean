import WeightedHilbert.RateSchedule
import WeightedHilbert.RateInsert
import WeightedHilbert.RatePlace
import WeightedHilbert.RatePacketFormulas
import WeightedHilbert.RateProfiles
import WeightedHilbert.RateFinite

/-!
# Near-extremizers for each large N

Use the largest dyadic parameter whose proved size bound fits
inside N. The finitely many small values are covered by
nonnegativity of the finite optimum.
-/
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace WeightedHilbert.Rate
open Insertion
variable {n N : ℕ} {ι : Type} [Fintype ι] {x b : ι → ℝ} {u : ι → ℂ} {a μ : ℝ}

theorem examples : Examples answer := by
  obtain ⟨a,h⟩ := crossing_exists
  have ha : a ≤ 1 := by
    have hl := (abs_lt.mp h.location).2
    norm_num [Pencil.c] at hl
    linarith only [hl]
  exact examples_of_steps h.pos.le (steps_of_packets h.pos.le
    (packets h.pos ha (packet_profiles h) placement))

lemma dyadic_choice {C L : ℝ} {j : ℕ} (hC : 0 < C) (h : C * R j ≤ L) :
    ∃ m, j ≤ m ∧ C*R m ≤ L ∧ L ≤ 2*C*R m := by
  have h' : R j ≤ L/C := (le_div_iff₀ hC).mpr (by rwa [mul_comm])
  have h₁ : 1 ≤ R j := one_le_pow₀ (by norm_num)
  obtain ⟨m,h₂,h₃⟩ := exists_nat_pow_near (h₁.trans h') (by norm_num : (1:ℝ)<2)
  refine ⟨m,?_,?_,?_⟩
  · by_contra! hj
    have ht : (2:ℝ)^(m+1) ≤ 2^j := pow_le_pow_right₀ (by norm_num) hj
    exact (ht.trans h').not_gt h₃
  · rw [mul_comm]; exact (le_div_iff₀ hC).mp h₂
  · rw [pow_succ,div_lt_iff₀ hC] at h₃
    unfold R
    linarith only [h₃]

lemma examples_rate (ha : 0 < μ) (h : Examples μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → μ - finiteConstant N ≤ C / Real.log N ^ 4 := by
  obtain ⟨C,hC,he⟩ := h
  obtain ⟨j,hj⟩ := eventually_atTop.1 he
  have hCp : 0 < C := by linarith
  have hr := R_pos j
  refine ⟨max (C * (2*C)^4) (μ * (C * R j)^4),by positivity,?_⟩
  intro N hN
  have hl := Real.log_pos (show (1:ℝ)<N by exact_mod_cast (show 1 < N by omega))
  rw [le_div_iff₀ (by positivity)]
  rcases le_total (Real.log N) (C * R j) with hsmall|hbig
  · refine le_trans ?_ (le_max_right _ _)
    exact mul_le_mul (sub_le_self _ (finite_nonneg hN))
      (pow_le_pow_left₀ hl.le hsmall 4) (by positivity) ha.le
  obtain ⟨m,hm,h₁,h₂⟩ := dyadic_choice hCp hbig
  obtain ⟨X,hw,hn,he⟩ := hj m hm
  have hn' : size X ≤ N :=
    hn.trans ((Real.le_log_iff_exp_le (by positivity : (0:ℝ)<N)).mp h₁)
  have hh := (div_le_iff₀ hw).mp (finite_of_state hN X hw hn')
  have hd : μ - finiteConstant N ≤ C / (R m)^4 := by
    apply (mul_le_mul_iff_left₀ hw).mp
    linarith only [he,hh]
  have hr' := R_pos m
  refine le_trans ?_ (le_max_left _ _)
  refine (mul_le_mul hd (pow_le_pow_left₀ hl.le h₂ 4) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow]
  field_simp

/-- The near-extremizers do not rely on either large computation. -/
theorem finite_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → answer - finiteConstant N ≤ C / Real.log N ^ 4 := by
  obtain ⟨a,h⟩ := crossing_exists
  exact examples_rate (lt_trans (by norm_num [Pencil.L]) h.digits.1) examples

end WeightedHilbert.Rate
