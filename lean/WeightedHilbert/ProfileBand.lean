import WeightedHilbert.GapLoss

/-!
# A small interval where the first two sites are consecutive

We use coordinates t in [3/10,31/100] measured in units of the gap.
After rescaling by the two spacings, neither exponent has a correction.
The two evaluation points for the unit string differ by at most twice
the loss on this gap.
-/
noncomputable section
open Set
namespace WeightedHilbert.Profile
open Strings Stopping Regular

def zone : Set ℝ := Icc (3/10) (31/100)

structure Tilt (p q t δ : ℝ) : Prop where
  forward : p ∈ Icc η 1
  backward : q ∈ Icc η 1
  test : t ∈ zone
  gap : δ = 1 - min p q

variable {p q t δ : ℝ}

namespace Tilt
variable (h : Tilt p q t δ)
include h

lemma pp : 0 < p := lt_of_lt_of_le (by norm_num [η]) h.forward.1
lemma pq : 0 < q := lt_of_lt_of_le (by norm_num [η]) h.backward.1
lemma pt : 0 < t := lt_of_lt_of_le (by norm_num) h.test.1
lemma pc : 0 < 1-t := by linarith only [h.test.2]
lemma nonneg : 0 ≤ δ := by
  rw [h.gap]
  exact sub_nonneg.mpr ((min_le_left _ _).trans h.forward.2)

lemma ratios : |q-p| ≤ δ := by
  rw [h.gap,abs_le]
  constructor <;> linarith only [h.forward.2,h.backward.2,min_le_left p q,min_le_right p q]

lemma v : t/p ∈ Icc (3/10 : ℝ) (1/3) := by
  have h₁ := h.forward.1
  unfold η at h₁
  constructor
  · rw [le_div_iff₀ h.pp]; linarith only [h.forward.2,h.test.1]
  · rw [div_le_iff₀ h.pp]; linarith only [h₁,h.test.2]

lemma w : (1-t)/q ∈ Icc (69/100 : ℝ) (3/4) := by
  have h₁ := h.backward.1
  unfold η at h₁
  constructor
  · rw [le_div_iff₀ h.pq]; linarith only [h.backward.2,h.test.2]
  · rw [div_le_iff₀ h.pq]; linarith only [h₁,h.test.1]

lemma uncorrected : t/p ∉ band ∧ (1-t)/q ∉ band := by
  constructor
  · rintro (hs|hs) <;> linarith only [hs.1,h.v.2]
  · rintro (hs|hs)
    · linarith only [h.w.1, hs.2]
    · linarith only [h.w.2, hs.1]

lemma displacement : |t/p - (1-(1-t)/q)| ≤ 2*δ := by
  have hd : 0 < min p q := lt_min h.pp h.pq
  have h₁ := one_le_div h.pp |>.mpr h.forward.2
  have h₂ := one_le_div h.pq |>.mpr h.backward.2
  have hp := div_le_div_of_nonneg_left zero_le_one hd (min_le_left p q)
  have hq := div_le_div_of_nonneg_left zero_le_one hd (min_le_right p q)
  have ha : 1/min p q - 1 ≤ 2*δ := by
    have hv : 1-δ = min p q := by rw [h.gap]; ring
    have hb : (1:ℝ)/2 ≤ min p q :=
      (show (1:ℝ)/2 ≤ η by norm_num [η]).trans (le_min h.forward.1 h.backward.1)
    rw [sub_le_iff_le_add,div_le_iff₀ hd]
    nlinarith only [hv,mul_le_mul_of_nonneg_left hb h.nonneg]
  rw [abs_le,div_eq_mul_one_div t p,div_eq_mul_one_div (1-t) q]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ h.pt.le,
      mul_le_mul_of_nonneg_left h₂ h.pc.le,h.nonneg]
  · linarith only [ha,mul_le_mul_of_nonneg_left hp h.pt.le,mul_le_mul_of_nonneg_left hq h.pc.le]

end Tilt

lemma no_band {n : ℕ} (m : Fin n → ℝ) (D : ℝ) (i : Fin n) (p : ℝ)
    {v : ℝ} (hv : v ∉ band) : k (ray m D i) p v = K m i v := by
  simp only [k,ray,R]
  split <;> simp [hv]

end WeightedHilbert.Profile
