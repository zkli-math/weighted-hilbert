import WeightedHilbert.RateInsertUpper

/-!
# Choosing the subdivision and controlling the number of sites

Let B = 2^m and M = 8 B^4. The two tails of every old pole together
cost at most a quarter of the total exterior integral under the stopping
condition. The cell count contributes at most 256 B^8 copies per site.
-/
noncomputable section
namespace WeightedHilbert.Rate.Insert
open Insertion Set MeasureTheory

variable {X Y : State} {k m : ℕ} {a μ C : ℝ} {up : Bool}

def mesh (m : ℕ) : ℕ := 8 * ((2:ℕ)^m)^4

lemma mesh_pos (m : ℕ) : 1 ≤ mesh m := by
  change 0 < mesh m
  unfold mesh
  positivity

lemma mesh_cast (m : ℕ) : (mesh m : ℝ) = 8 * (R m)^4 := by
  unfold mesh R
  push_cast
  rfl

lemma R_le (h : k ≤ m) : R k ≤ R m := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h

lemma R_one (m : ℕ) : 1 ≤ R m := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

lemma distortion_bound (h : k ≤ m) : distortion (mesh m) - 1 ≤ 1 / (R k)^4 := by
  have hr := R_pos k
  have hb := R_pos m
  rw [distortion, add_sub_cancel_left, mesh_cast]
  apply le_trans _ (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
    (pow_pos hr 4) (pow_le_pow_left₀ hr.le (R_le h) 4))
  field_simp
  norm_num

lemma distortion_range (m : ℕ) : 1 ≤ distortion (mesh m) ∧ distortion (mesh m) ≤ 2 := by
  have h₁ := distortion_bound (le_refl m)
  have h₂ := one_le_pow₀ (R_one m) (n := 4)
  constructor
  · rw [distortion]
    exact le_add_of_nonneg_right (by positivity)
  have h₃ : 1/(R m)^4 ≤ 1 := by rw [div_le_iff₀ (pow_pos (R_pos m) 4)]; linarith
  linarith

lemma available (hw : 0 < wt X) (hold : wt X / (R m)^4 < X.V) (k : ℕ) :
    X.V ≤ 512 * width k * factor (cells (mesh m) hw (width_pos k)) := by
  have h := cells_lower hw (width_pos k) (mesh_pos m)
  have he : 2 / (mesh m:ℝ) * wt X = (wt X / (R m)^4)/4 := by
    rw [mesh_cast]
    ring
  rw [he] at h
  have hV := (div_pos hw (pow_pos (R_pos m) 4)).trans hold
  linarith only [h,hV,hold]

lemma count_round (hp : Packet a μ C k up Y) (hC : 1 ≤ C)
    (hk : 2*C^2 + 300 ≤ R k) (hkm : k ≤ m) (hw : 0 < wt X) :
    size (enlarged (cells_packing hw (width_pos k) (mesh m)) hp.inside) ≤
      (R m)^100 * size X := by
  have hB := R_pos m
  have hB' := R_one m
  have hC' : C ≤ R m := by nlinarith [R_le hkm]
  have hbig : 257 ≤ R m := by nlinarith [R_le hkm]
  have hN : 0 ≤ size X := Nat.cast_nonneg _
  have hY : size Y ≤ (R m)^10 := by
    apply hp.card.trans
    rw [width, show (R m)^10 = (R m)^9 * R m from pow_succ _ _, mul_comm C]
    exact mul_le_mul (pow_le_pow_left₀ (R_pos k).le (R_le hkm) _) hC'
      (by linarith) (by positivity)
  have ht := cells_count X (mesh_pos m)
  rw [mesh_cast] at ht
  have hpoly : 1 + 256*(R m)^18 ≤ (R m)^100 := by
    apply le_trans _ (pow_le_pow_right₀ hB' (show 19 ≤ (100:ℕ) by decide))
    have h₁ := one_le_pow₀ hB' (n := 18)
    have h₂ := mul_le_mul_of_nonneg_right hbig (pow_nonneg hB.le 18)
    rw [show (R m)^19 = R m * (R m)^18 from pow_succ' _ _]
    linarith only [h₁,h₂]
  rw [size_enlarged]
  apply le_trans _ (mul_le_mul_of_nonneg_right hpoly hN)
  calc
    _ ≤ size X + (4 * (8 * (R m)^4)^2 * size X) * (R m)^10 := by
      exact add_le_add le_rfl (mul_le_mul ht hY (Nat.cast_nonneg _) (by positivity))
    _ = _ := by ring

lemma length_nn (Y : State) : 0 ≤ spanLength Y.family.x Y.family.b := measureReal_nonneg

lemma length_error (hp : Packet a μ C k up Y) (hkm : k ≤ m) :
    (distortion (mesh m)-1) * spanLength Y.family.x Y.family.b ≤
      C / (R k)^4 * wt Y := by
  have h := mul_le_mul (distortion_bound hkm) hp.length (length_nn _) (by positivity)
  exact h.trans_eq (by ring)

lemma length_small (hp : Packet a μ C k up Y) (hC : 1 ≤ C)
    (hk : 2*C^2 + 300 ≤ R k) (hkm : k ≤ m) :
    C * ((distortion (mesh m)-1) * spanLength Y.family.x Y.family.b) ≤ wt Y/2 := by
  have hr := pow_pos (R_pos k) 4
  have hl : 2*C^2 ≤ (R k)^4 := by
    linarith only [hk, le_self_pow₀ (n := 4) (R_one k) (by decide)]
  apply le_trans (mul_le_mul_of_nonneg_left (length_error hp hkm) (by linarith : 0 ≤ C))
  rw [← mul_assoc, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hr]
  linarith only [mul_le_mul_of_nonneg_right hl hp.pos.le]

end WeightedHilbert.Rate.Insert
