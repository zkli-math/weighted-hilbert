import WeightedHilbert.BearingBand

/-!
# The normalized kernel on a marked block

On a block with small distortion, the distances are close to
integer multiples of the least spacing. On every other block it
suffices that both kernels take values in the unit interval.
-/
noncomputable section
namespace WeightedHilbert.Bearing.Band.Inside
open Profile

variable {n : ℕ} {x b : Fin n → ℝ} {B : Block b} {i j : Fin B.len}

def factor (x b : Fin n → ℝ) (I J : Fin n) :=
  √(b I) * √(b J) / (x J-x I)

lemma site_lt (hij : i < j) : B.site i < B.site j := by
  rw [Fin.lt_def,Block.val,Block.val]
  exact Nat.add_lt_add_left hij _

lemma grid_gap (hij : i < j) : 1 ≤ grid B.len j - grid B.len i := by
  have he : (i.val:ℝ) + 1 ≤ (j.val:ℝ) := by
    exact_mod_cast (show i.val+1 ≤ j.val from hij)
  rw [grid,grid]
  linarith only [he]

lemma geom_mean_le {p q d : ℝ} (hp : p ≤ d) (hq : q ≤ d) (hd : 0 ≤ d) :
    √p * √q ≤ d := by
  exact (mul_le_mul (Real.sqrt_le_sqrt hp) (Real.sqrt_le_sqrt hq)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hd)

lemma geom_mean_ge {p q d : ℝ} (hp : d ≤ p) (hq : d ≤ q) (hd : 0 ≤ d) :
    d ≤ √p * √q := by
  exact (Real.mul_self_sqrt hd).symm.le.trans
    (mul_le_mul (Real.sqrt_le_sqrt hp) (Real.sqrt_le_sqrt hq)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma factor_range (hx : StrictMono x) (hb : Admissible x b)
    {I J : Fin n} (hij : I < J) :
    0 ≤ factor x b I J ∧ factor x b I J ≤ 1 := by
  have hd := sub_pos.mpr (hx hij)
  obtain ⟨hp,hq⟩ := max_le_iff.mp (Compression.max_le_gap hx hb hij)
  unfold factor
  exact ⟨by positivity,(div_le_one hd).mpr (geom_mean_le hp hq hd.le)⟩

lemma compare {q d r g e : ℝ} (hr : 0 < r) (hd : r ≤ d) (hg : 1 ≤ g) (he : 0 ≤ e)
    (hl : r ≤ q) (hu : q ≤ r * (1 + 1000 * e))
    (hdg : |r*g - d| ≤ 200000*e*r) :
    |q/d - 1/g| ≤ 10^6*e := by
  have hd' := hr.trans_le hd
  have hg' := zero_lt_one.trans_le hg
  have h₁ : |q/d-r/d| ≤ 1000*e := by
    rw [← sub_div,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hl) hd'.le),div_le_iff₀ hd']
    linarith only [hu,mul_le_mul_of_nonneg_left hd he]
  have h₂ : |r/d-1/g| ≤ 200000*e := by
    rw [show r/d-1/g = (r*g-d)/(d*g) by field_simp,abs_div,
      abs_of_pos (mul_pos hd' hg'),div_le_iff₀ (mul_pos hd' hg')]
    exact hdg.trans (mul_le_mul_of_nonneg_left
      (hd.trans (le_mul_of_one_le_right hd'.le hg)) (by positivity))
  exact (abs_sub_le _ (r/d) _).trans (by linarith only [he,h₁,h₂])

lemma factor_close (hx : StrictMono x) (hb : Admissible x b) (hij : i < j) :
    |factor x b (B.site i) (B.site j) - 1 / (grid B.len j-grid B.len i)| ≤
      10^6 * errB x B := by
  have hij' := site_lt (B := B) hij
  have hg := grid_gap (B := B) hij
  have he := Inter.err_nn hx hb B
  by_cases hs : errB x B ≤ 1/10^6
  · have hr := Inter.radius_pos hb.pos B
    obtain ⟨hi,hi'⟩ := Inter.spacing_range hx hb hs i
    obtain ⟨hj,hj'⟩ := Inter.spacing_range hx hb hs j
    have hd := hi.trans ((le_max_left _ _).trans (Compression.max_le_gap hx hb hij'))
    refine compare hr hd hg he (geom_mean_ge hi hj hr.le)
      (geom_mean_le hi' hj' (by positivity)) ?_
    obtain ⟨hi₁,hi₂⟩ := abs_le.mp (Inter.grid_error hx hb hs i)
    obtain ⟨hj₁,hj₂⟩ := abs_le.mp (Inter.grid_error hx hb hs j)
    exact abs_le.mpr ⟨by linarith only [hi₁,hj₂],by linarith only [hi₂,hj₁]⟩
  obtain ⟨h₁,h₂⟩ := factor_range hx hb hij'
  have h₃ := one_div_le_one_div_of_le zero_lt_one hg
  rw [div_one] at h₃
  have h₄ := one_div_nonneg.mpr (zero_le_one.trans hg)
  exact abs_le.mpr ⟨by linarith only [h₁,h₃,hs],by linarith only [h₂,h₄,hs]⟩

end WeightedHilbert.Bearing.Band.Inside
