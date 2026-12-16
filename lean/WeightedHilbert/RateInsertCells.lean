import WeightedHilbert.RateInsertCapture

/-!
# Small disjoint insertion cells

Center M separated cells of radius L/(16M) in the middle half of an
exterior interval of length L. Every point in these cells has distance
at least L/8 to every old pole. Thus the density oscillation is bounded by the
factor 1 + 4/M even for poles that are in their tails.
-/
noncomputable section
namespace WeightedHilbert.Rate.Insert
open Insertion Set Metric

variable {X : State} {M : ℕ}

def distortion (M : ℕ) : ℝ := 1 + 4 / (M:ℝ)

lemma density_pos (hw : 0 < wt X) {z : ℝ} (hz : z ∉ occupied X.family.x X.family.b) :
    0 < density X.family.x X.family.m z := by
  have hm : ∃ i, 0 < X.family.m i := by
    by_contra! h
    exact hw.not_ge (Finset.sum_nonpos fun i _ =>
      div_nonpos_of_nonpos_of_nonneg (h i) (X.family.adm.pos i).le)
  obtain ⟨i,hi⟩ := hm
  exact (div_pos hi (sq_pos_of_ne_zero (abs_pos.mp (outside_dist i hz)))).trans_le
    (Finset.single_le_sum (f := fun j => pole X.family.x X.family.m j z)
      (fun j _ => div_nonneg (X.family.nn j) (sq_nonneg _)) (Finset.mem_univ i))

namespace Piece

def radius (s : Piece X M) : ℝ := s.len / (16 * (M:ℝ))

def center (s : Piece X M) (j : Fin M) : ℝ :=
  s.left + s.len / 4 + 8 * (j.val:ℝ) * s.radius

def disk (s : Piece X M) (j : Fin M) : Set ℝ := closedBall (s.center j) s.radius

variable (s : Piece X M) (j : Fin M)

lemma radius_pos (hM : 0 < M) : 0 < s.radius :=
  div_pos s.len_pos (by positivity)

lemma radius_mul (hM : 0 < M) : (M:ℝ) * s.radius = s.len / 16 := by
  rw [radius]
  have : 0 < (M:ℝ) := by positivity
  field_simp

lemma center_bounds :
    s.left + s.len / 4 ≤ s.center j ∧ s.center j ≤ s.left + 3*s.len / 4 := by
  have hM := Nat.zero_lt_of_lt j.isLt
  have hr := s.radius_pos hM
  have hj : (j.val:ℝ) ≤ (M:ℝ) := by exact_mod_cast j.isLt.le
  rw [center]
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · linarith only [mul_le_mul_of_nonneg_right hj hr.le, s.radius_mul hM]

lemma disk_bounds {z : ℝ} (hz : z ∈ s.disk j) :
    s.left + s.len / 8 ≤ z ∧ z ≤ s.right - s.len / 8 := by
  have hM := Nat.zero_lt_of_lt j.isLt
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hr := s.radius_pos hM
  have hle := le_mul_of_one_le_left hr.le hm
  rw [s.radius_mul hM] at hle
  rw [disk, mem_closedBall, Real.dist_eq, abs_le] at hz
  have he : s.len = s.right - s.left := rfl
  obtain ⟨hl,hu⟩ := s.center_bounds j
  constructor <;> linarith

lemma disk_subset : s.disk j ⊆ s.interior := by
  intro z hz
  obtain ⟨hl,hu⟩ := s.disk_bounds j hz
  have h := s.len_pos
  exact ⟨by linarith, by linarith⟩

lemma disk_outside : s.disk j ⊆ (occupied X.family.x X.family.b)ᶜ :=
  (s.disk_subset j).trans s.outside

lemma disk_separated {z : ℝ} (hz : z ∈ s.disk j) (i : X.I) :
    s.len / 8 ≤ |z-X.family.x i| := by
  obtain ⟨hl,hu⟩ := s.disk_bounds j hz
  have hsite := X.family.site_mem i
  by_cases he : X.family.x i ≤ s.left
  · exact le_trans (by linarith) (le_abs_self _)
  have he' : s.right ≤ X.family.x i :=
    le_of_not_gt fun h => s.outside ⟨not_le.mp he,h⟩ hsite
  exact le_trans (by linarith) (neg_le_abs _)

lemma disk_disjoint (i : Fin M) (h : i ≠ j) : Disjoint (s.disk i) (s.disk j) := by
  have hM := Nat.zero_lt_of_lt j.isLt
  have hr := s.radius_pos hM
  have hgap (a b : Fin M) (e : a < b) : s.center a + s.radius < s.center b - s.radius := by
    have he : (a.val:ℝ) + 1 ≤ b.val := by exact_mod_cast (show a.val + 1 ≤ b.val from e)
    unfold center
    linarith only [mul_le_mul_of_nonneg_right he hr.le,hr]
  refine disjoint_left.mpr fun z hi hj => ?_
  rw [disk, mem_closedBall, Real.dist_eq, abs_le] at hi hj
  rcases lt_or_gt_of_ne h with e|e
  · linarith [hgap i j e]
  · linarith [hgap j i e]

lemma disk_oscillation {z y : ℝ} (hz : z ∈ s.disk j) (hy : y ∈ s.disk j) :
    density X.family.x X.family.m z ≤ distortion M * density X.family.x X.family.m y := by
  have hM := Nat.zero_lt_of_lt j.isLt
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hp : 0 < (M:ℝ) := by positivity
  have hd : (1+1/(M:ℝ))^2 ≤ distortion M := by
    rw [distortion]
    field_simp
    nlinarith
  have ht : |y-z| ≤ 2*s.radius := by
    have h₁ := hy
    have h₂ := hz
    rw [disk, mem_closedBall, Real.dist_eq, abs_le] at h₁ h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (density_nonneg _ X.family.nn _))
  apply compare_density (s.disk_outside j hz) (s.disk_outside j hy)
  intro i
  have he : 2*s.radius ≤ 1/(M:ℝ) * |z-X.family.x i| := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hp]
    linarith only [s.radius_mul hM,s.disk_separated j hz i]
  linarith only [abs_sub_le y z (X.family.x i), ht, he]

lemma exists_low : ∃ z ∈ s.disk j, IsMinOn (density X.family.x X.family.m) (s.disk j) z := by
  have hr := s.radius_pos (Nat.zero_lt_of_lt j.isLt)
  apply (isCompact_closedBall _ _).exists_isMinOn ⟨_,mem_closedBall_self hr.le⟩
  intro z hz
  apply ContinuousAt.continuousWithinAt
  apply density_continuousAt
  intro i he
  exact s.disk_outside j hz (he.symm ▸ X.family.site_mem i)

def lowPoint : ℝ := Classical.choose (s.exists_low j)

lemma lowPoint_mem : s.lowPoint j ∈ s.disk j := (Classical.choose_spec (s.exists_low j)).1

def level : ℝ := density X.family.x X.family.m (s.lowPoint j)

lemma level_pos (hw : 0 < wt X) : 0 < s.level j :=
  density_pos hw (s.disk_outside j (s.lowPoint_mem j))

lemma level_bounds {z : ℝ} (hz : z ∈ s.disk j) :
    s.level j ≤ density X.family.x X.family.m z ∧
    density X.family.x X.family.m z ≤ distortion M * s.level j :=
  ⟨(Classical.choose_spec (s.exists_low j)).2 hz,
    s.disk_oscillation j hz (s.lowPoint_mem j)⟩

lemma midpoint_bound : density X.family.x X.family.m s.midpoint ≤ 4 * s.level j := by
  have hmem := s.disk_subset j (s.lowPoint_mem j)
  have hy : |s.lowPoint j - s.midpoint| ≤ s.len/2 := by
    obtain ⟨hl,hu⟩ := hmem
    unfold midpoint len
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [← show (2:ℝ)^2 = 4 by norm_num]
  apply compare_density (s.outside s.midpoint_mem) (s.outside hmem)
  intro i
  have hdist : s.len/2 ≤ |s.midpoint-X.family.x i| := by
    by_cases h : X.family.x i ≤ s.left
    · exact le_trans (by unfold len midpoint; linarith) (le_abs_self _)
    have he : s.right ≤ X.family.x i := le_of_not_gt fun e =>
      s.outside ⟨not_le.mp h,e⟩ (X.family.site_mem i)
    exact le_trans (by unfold len midpoint; linarith) (neg_le_abs _)
  linarith only [abs_sub_le (s.lowPoint j) s.midpoint (X.family.x i), hy, hdist]

end Piece

end WeightedHilbert.Rate.Insert
