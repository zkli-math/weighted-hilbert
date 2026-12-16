import WeightedHilbert.BearingLocal

/-!
# The cost at one site

The factor r increases the trial interval at sites with widely spaced
neighbors. Charge an amount t at every site. The remaining charge is
proportional to 1/r^4 and can be paid from the fourth-power estimate.
-/
noncomputable section
open Finset
open scoped Classical
namespace WeightedHilbert.Bearing.Band.Local
open Profile Strings

variable {n K : ℕ} {x b r P Q : Fin n → ℝ} {L t C : ℝ} {s : Finset (Fin n)}
    {u : Fin n → ℂ}

def lengthLog (K : ℕ) := 1 + Real.log (2*(K:ℝ))

lemma length_le (hk : 1 ≤ K) : 1 ≤ lengthLog K := by
  have h : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  exact le_add_of_nonneg_right (Real.log_nonneg (by linarith only [h] : 1 ≤ 2*(K:ℝ)))

lemma pay_const (b P : Fin n → ℝ) (u : Fin n → ℂ) (c : ℝ) :
    pay b (fun i => c * P i) u = c * pay b P u := by
  unfold pay
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma pay_mono (hb : ∀ i, 0 < b i) (hu : OnList u s)
    (he : ∀ i ∈ s, P i ≤ Q i) : pay b P u ≤ pay b Q u := by
  refine sum_le_sum fun i _ => ?_
  by_cases hi : u i = 0
  · simp [Profile.sizeOf,mass,hi]
  exact mul_le_mul_of_nonneg_left (he i (hu i hi)) (size_nonneg hb u i)

def trial (L t z : ℝ) := (t/L)*z
def factor (L t : ℝ) := L^4/t^7
def site (L t z : ℝ) := t + factor L t * (1/z^4)

lemma factor_large (hL : 1 ≤ L) (ht : 0 < t) (ho : t ≤ 1) :
    1 / t ≤ factor L t := by
  have hp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  rw [factor,div_le_div_iff₀ ht (by positivity),one_mul]
  exact (pow_le_of_le_one ht.le ho (by decide : 7 ≠ 0)).trans
    (le_mul_of_one_le_left ht.le (one_le_pow₀ hL))

lemma stop (hL : 1 ≤ L) (ht : 0 < t) {z : ℝ} (hz : 0 < z) :
    1 / trial L t z ≤ site L t z := by
  have hp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have he : 1 / trial L t z = (L/(t^2*z))*t := by unfold trial; field_simp
  have hh : factor L t * (1/z^4) = (L/(t^2*z))^4*t := by unfold factor; field_simp
  rw [he,site,hh]
  rcases le_total (L/(t^2*z)) 1 with h|h
  · exact (mul_le_of_le_one_left ht.le h).trans (le_add_of_nonneg_right (by positivity))
  exact (mul_le_mul_of_nonneg_right (le_self_pow₀ h (by decide : 4 ≠ 0)) ht.le).trans
    (le_add_of_nonneg_left ht.le)

lemma visit (hk : 1 ≤ K) (ht : 0 < t) (ho : t ≤ 1)
    (hr : Scales x b r (lengthLog K/t^2)) (hc : 0 < C) (i : Fin n)
    (h : ∑ j ∈ s, r j * Rate.kernel x b j i ≤
      C * (if ActiveBlock b i then Real.log (2*(K:ℝ)) else lengthLog K/t^2)) :
    ∑ j ∈ s, trial (lengthLog K) t (r j) * Rate.kernel x b j i ≤
      C * site (lengthLog K) t (r i) := by
  have hL := length_le hk
  have hp : 0 < lengthLog K := lt_of_lt_of_le zero_lt_one hL
  simp only [trial,mul_assoc,← mul_sum]
  refine (mul_le_mul_of_nonneg_left h (div_pos ht hp).le).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hc.le
  by_cases hi : ActiveBlock b i
  · rw [if_pos hi]
    have hr' := (hr.bounds i).1
    have h₁ := mul_le_mul_of_nonneg_left
      (show Real.log (2*(K:ℝ)) ≤ lengthLog K from le_add_of_nonneg_left zero_le_one)
      (div_pos ht hp).le
    rw [div_mul_cancel₀ _ hp.ne'] at h₁
    unfold site factor
    exact h₁.trans (le_add_of_nonneg_right (by positivity))
  rw [if_neg hi,hr.plain i hi,site,one_pow,div_one,mul_one]
  have he : t / lengthLog K * (lengthLog K/t^2) = 1/t := by field_simp
  rw [he]
  exact (factor_large hL ht ho).trans (le_add_of_nonneg_left ht.le)

end WeightedHilbert.Bearing.Band.Local
