import WeightedHilbert.RateProductData

/-!
# Bounds away from poles of the other factors

The separation by 1000 times the larger radius provides uniform denominator
bounds for every pair of distinct copies.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators
namespace WeightedHilbert.Rate.Product

variable {ι : Type} {n k : ℕ}
variable {a μ C ε : ℝ} {v : Fin n → ℂ} {t r : ι → ℝ}

/-- Only the relative separation is needed for the local product formula. -/
structure Spacing (t r : ι → ℝ) : Prop where
  pos : ∀ A, 0 < r A
  sep : ∀ A B, A ≠ B → 1000 * max (r A) (r B) ≤ |t A - t B|

lemma placed_spacing [Fintype ι] [DecidableEq ι] (hp : Placed k C ε t r) : Spacing t r :=
  ⟨fun A => zero_lt_one.trans_le (hp.scale A).1, hp.sep⟩

lemma small_mid (hn : n ≤ 43) (j : Fin n) : |mid n j| ≤ 22 := by
  have h : (n:ℝ) ≤ 43 := by exact_mod_cast hn
  have hj : (j.val:ℝ) < n := Nat.cast_lt.mpr j.isLt
  have hp : (0:ℝ) ≤ j.val := Nat.cast_nonneg _
  rw [mid, grid, abs_le]
  constructor <;> linarith

lemma mid_rev (n : ℕ) (j : Fin n) : mid n j.rev = -mid n j := by
  rw [mid, mid, grid, grid, Fin.val_rev, Nat.cast_sub (show j.val + 1 ≤ n from j.isLt),
    Nat.cast_add, Nat.cast_one]
  ring

lemma val_norm (hv : ProductData a μ v) (j : Fin n) : ‖v j‖ ≤ 3 := by
  have h := hv.bound j
  rw [mass, Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (v j)]

lemma uniform_sum {x : Fin n → ℂ} {M : ℝ} (hn : n ≤ 43) (hM : 0 ≤ M)
    (hx : ∀ j, ‖x j‖ ≤ M) : ‖∑ j, x j‖ ≤ 43 * M := by
  have h : (n:ℝ) ≤ 43 := by exact_mod_cast hn
  apply (norm_sum_le_of_le Finset.univ (n := fun _ => M) (fun j _ => hx j)).trans
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h hM

lemma radius_pos (hp : Spacing t r) (A : ι) : 0 < r A :=
  hp.pos A

lemma sep_left (hp : Spacing t r) {B A : ι} (h : A ≠ B) :
    1000 * r B ≤ |t B - t A| :=
  (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num : (0:ℝ) ≤ 1000)).trans
    (hp.sep B A h.symm)

lemma sep_right (hp : Spacing t r) {B A : ι} (h : A ≠ B) :
    1000 * r A ≤ |t B - t A| :=
  (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0:ℝ) ≤ 1000)).trans
    (hp.sep B A h.symm)

lemma dist_pos (hp : Spacing t r) {B A : ι} (h : A ≠ B) : 0 < |t B - t A| :=
  (mul_pos (by norm_num) (radius_pos hp B)).trans_le (sep_left hp h)

lemma site_shift (hp : Spacing t r) (hn : n ≤ 43) (i : ι × Fin n) :
    |sites t r n i - t i.1| ≤ 22 * r i.1 := by
  rw [sites, add_sub_cancel_left, abs_mul, abs_of_pos (radius_pos hp _), mul_comm]
  exact mul_le_mul_of_nonneg_right (small_mid hn _) (radius_pos hp _).le

lemma off_center (hp : Spacing t r) (hn : n ≤ 43) {i : ι × Fin n}
    {A : ι} (h : A ≠ i.1) :
    9/10 * |t i.1 - t A| ≤ |sites t r n i - t A| := by
  have h1 := abs_sub_le (t i.1) (sites t r n i) (t A)
  rw [abs_sub_comm (t i.1) (sites t r n i)] at h1
  linarith [sep_left hp h, site_shift hp hn i, radius_pos hp i.1]

lemma off_site (hp : Spacing t r) (hn : n ≤ 43) {i : ι × Fin n}
    {A : ι} (h : A ≠ i.1) (j : Fin n) :
    9/10 * |t i.1 - t A| ≤ |sites t r n i - sites t r n (A,j)| := by
  have h1 := abs_sub_le (t i.1) (sites t r n i) (t A)
  rw [abs_sub_comm (t i.1) (sites t r n i)] at h1
  have h2 := abs_sub_le (sites t r n i) (sites t r n (A,j)) (t A)
  have h3 : |sites t r n (A,j) - t A| ≤ 22 * r A := site_shift hp hn (A,j)
  linarith [sep_left hp h, sep_right hp h, site_shift hp hn i, dist_pos hp h]

lemma site_ne (hp : Spacing t r) (hn : n ≤ 43) {i : ι × Fin n}
    {A : ι} (h : A ≠ i.1) (j : Fin n) : sites t r n i ≠ sites t r n (A,j) :=
  sub_ne_zero.mp (abs_pos.mp ((mul_pos (by norm_num) (dist_pos hp h)).trans_le
    (off_site hp hn h j)))

lemma factor_close (hp : Spacing t r) (hv : ProductData a μ v)
    {i : ι × Fin n} {A : ι} (h : A ≠ i.1) :
    ‖factor t r v A (sites t r n i) - 1‖ ≤ 150 * (r A / |t i.1 - t A|) := by
  have hd := dist_pos hp h
  have hr := radius_pos hp A
  rw [factor, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul]
  apply le_trans (uniform_sum hv.size (M := 10/3 * (r A / |t i.1 - t A|)) (by positivity) ?_)
  · linarith [div_pos hr hd]
  intro j
  rw [norm_div, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr]
  have hs := off_site hp hv.size h j
  apply (div_le_div₀ (by positivity : 0 ≤ r A * 3)
    (mul_le_mul_of_nonneg_left (val_norm hv j) hr.le)
    (by positivity : 0 < 9/10 * |t i.1-t A|) hs).trans_eq
  ring

lemma factor_lower (hp : Spacing t r) (hv : ProductData a μ v)
    {i : ι × Fin n} {A : ι} (h : A ≠ i.1) :
    1/2 ≤ ‖factor t r v A (sites t r n i)‖ := by
  have hn := norm_le_norm_add_norm_sub (factor t r v A (sites t r n i)) (1:ℂ)
  rw [norm_one] at hn
  have hr : r A / |t i.1 - t A| ≤ 1/1000 :=
    (div_le_iff₀ (dist_pos hp h)).mpr (by linarith [sep_right hp h])
  linarith [factor_close hp hv h]

lemma factor_ne (hp : Spacing t r) (hv : ProductData a μ v)
    {i : ι × Fin n} {A : ι} (h : A ≠ i.1) :
    factor t r v A (sites t r n i) ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le (factor_lower hp hv h))

end WeightedHilbert.Rate.Product
