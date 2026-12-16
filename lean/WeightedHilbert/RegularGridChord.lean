import Mathlib.Analysis.Convex.Deriv
import WeightedHilbert.RegularDerivKernels

/-!
# Second derivative bounds and chord interpolation

Both kernel estimates use the error M (b-a)² / 8. The proof subtracts
a parabola whose second derivative is the curvature bound M.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators
namespace WeightedHilbert.RegularGrid

open Stopping Regular

def chordAt (a b x y v : ℝ) : ℝ := x * ((b-v)/(b-a)) + y * ((v-a)/(b-a))

private lemma chord_above {f f' f'' : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hM : 0 ≤ M) (h₁ : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (h₂ : ∀ t ∈ Icc a b, HasDerivAt f' (f'' t) t)
    (h₃ : ∀ t ∈ Icc a b, -M ≤ f'' t) {v : ℝ} (hv : v ∈ Icc a b) :
    f v ≤ chordAt a b (f a) (f b) v + M * (b-a)^2 / 8 := by
  let q := fun t => f t + M/2 * ((t-a)*(t-b))
  let q' := fun t => f' t + M/2 * ((t-a) + (t-b))
  have hq (t) (ht : t ∈ Icc a b) : HasDerivAt q (q' t) t := by
    have hd := ((hasDerivAt_id' t).sub_const a).fun_mul ((hasDerivAt_id' t).sub_const b)
    convert (h₁ t ht).fun_add (hd.const_mul (M/2)) using 1
    unfold q'
    ring
  have hq' (t) (ht : t ∈ Icc a b) : HasDerivAt q' (f'' t + M) t := by
    have hd := ((hasDerivAt_id' t).sub_const a).fun_add ((hasDerivAt_id' t).sub_const b)
    convert (h₂ t ht).fun_add (hd.const_mul (M/2)) using 1
    ring
  have hc : ConvexOn ℝ (Icc a b) q := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) (f' := q')
      (f'' := fun t => f'' t + M)
    · exact fun t ht => (hq t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hq t (interior_subset ht)).hasDerivWithinAt
    · exact fun t ht => (hq' t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      linarith [h₃ t (interior_subset ht)]
  have hh : 0 < b-a := sub_pos.mpr hab
  have h := hc.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
    (div_nonneg (sub_nonneg.mpr hv.2) hh.le)
    (div_nonneg (sub_nonneg.mpr hv.1) hh.le) (by field_simp; ring)
  have ha : q a = f a := by simp [q]
  have hb : q b = f b := by simp [q]
  rw [ha, hb, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show (b-v)/(b-a)*a + (v-a)/(b-a)*b = v by field_simp; ring] at h
  have ht : 0 ≤ M * (v - (a+b)/2)^2 := mul_nonneg hM (sq_nonneg _)
  unfold chordAt
  dsimp [q] at h
  linarith

theorem chord_error {f f' f'' : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hM : 0 ≤ M) (h₁ : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (h₂ : ∀ t ∈ Icc a b, HasDerivAt f' (f'' t) t)
    (h₃ : ∀ t ∈ Icc a b, |f'' t| ≤ M) {v : ℝ} (hv : v ∈ Icc a b) :
    |f v - chordAt a b (f a) (f b) v| ≤ M * (b-a)^2 / 8 := by
  have he := chord_above hab hM h₁ h₂ (fun t ht => (abs_le.mp (h₃ t ht)).1) hv
  have hf := chord_above (f := fun t => -f t) (f' := fun t => -f' t)
    (f'' := fun t => -f'' t) hab hM (fun t ht => (h₁ t ht).neg)
    (fun t ht => (h₂ t ht).neg)
    (fun t ht => neg_le_neg (abs_le.mp (h₃ t ht)).2) hv
  unfold chordAt at *
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- False chooses the value kernel. True chooses the signed derivative kernel. -/
def kernel (deriv : Bool) (z : ℝ) : ℝ := if deriv then gKer z else fKer z

def kerD (deriv : Bool) (z : ℝ) : ℝ :=
  if deriv then 2 * (z-2) / (1+z)^4 else -2 / (1+z)^3

def kerDD (deriv : Bool) (z : ℝ) : ℝ :=
  if deriv then 6 * (3-z) / (1+z)^5 else 6 / (1+z)^4

def curvature (deriv : Bool) (d : ℝ) : ℝ :=
  if deriv then 6 * (3 + |d|) / (1+d)^5 else 6 / (1+d)^4

lemma kernel_D (deriv : Bool) {z : ℝ} (hz : 0 < 1+z) :
    HasDerivAt (kernel deriv) (kerD deriv z) z := by
  have hd := hasDerivAt_id' z
  cases deriv
  · have hh := (hasDerivAt_const z (1:ℝ)).fun_div ((hd.const_add 1).pow 2)
      (pow_ne_zero 2 hz.ne')
    convert hh using 1
    simp only [Pi.pow_apply, kerD, Bool.false_eq_true, if_false, Nat.cast_ofNat, show 2-1 = 1 from rfl]
    field_simp
    ring
  · have hh := (hd.const_sub 1).fun_div ((hd.const_add 1).pow 3)
      (pow_ne_zero 3 hz.ne')
    convert hh using 1
    simp only [Pi.pow_apply, kerD, if_true, Nat.cast_ofNat, show 3-1 = 2 from rfl]
    field_simp
    ring

lemma kernel_DD (deriv : Bool) {z : ℝ} (hz : 0 < 1+z) :
    HasDerivAt (kerD deriv) (kerDD deriv z) z := by
  have hd := hasDerivAt_id' z
  cases deriv
  · have hh := (hasDerivAt_const z (-2:ℝ)).fun_div ((hd.const_add 1).pow 3)
      (pow_ne_zero 3 hz.ne')
    convert hh using 1
    simp only [Pi.pow_apply, kerDD, Bool.false_eq_true, if_false, Nat.cast_ofNat, show 3-1 = 2 from rfl]
    field_simp
    ring
  · have hh := ((hd.sub_const 2).const_mul 2).fun_div ((hd.const_add 1).pow 4)
      (pow_ne_zero 4 hz.ne')
    convert hh using 1
    simp only [Pi.pow_apply, kerDD, if_true, Nat.cast_ofNat, show 4-1 = 3 from rfl]
    field_simp
    ring

lemma curvature_bound (deriv : Bool) {z d : ℝ} (hd : 0 < 1+d) (hz : d ≤ z) :
    |kerDD deriv z| ≤ curvature deriv d := by
  have hp : 0 < 1+z := by linarith
  have ht := pow_le_pow_left₀ hd.le (add_le_add_left hz 1) 4
  cases deriv
  · simp only [kerDD, curvature, Bool.false_eq_true, if_false]
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) ht
  · have hr : |3-z| / (1+z) ≤ (3+|d|) / (1+d) := by
      rw [div_le_div_iff₀ hp hd]
      have hx : |3-z| ≤ 3+|d|+(z-d) := by
        rw [abs_le]
        constructor <;> linarith [le_abs_self d, neg_le_abs d]
      have ha : 0 ≤ (3+|d|-(1+d))*(z-d) :=
        mul_nonneg (by linarith [le_abs_self d]) (by linarith)
      linarith [mul_le_mul_of_nonneg_right hx hd.le]
    simp only [kerDD, curvature, if_true, abs_div, abs_mul]
    rw [abs_of_pos (by positivity : 0 < (1+z)^5), abs_of_pos (by norm_num : (0:ℝ) < 6)]
    calc
      _ = 6 * (|3-z|/(1+z)) / (1+z)^4 := by field_simp
      _ ≤ 6 * ((3+|d|)/(1+d)) / (1+d)^4 :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr
          (by norm_num : (0:ℝ) ≤ 6)) (by positivity : 0 ≤ (1+z)^4)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) ht)
      _ = _ := by field_simp

def cellError (deriv : Bool) (d Y a b : ℝ) : ℝ :=
  ((b-a)*Y)^2 / 8 * curvature deriv d

/-- The argument is c v with either sign of c. Y bounds its absolute slope. -/
theorem kernel_chord (deriv : Bool) {a b c d Y : ℝ} (hab : a < b)
    (hd : 0 < 1+d) (hY : |c| ≤ Y) (hc : ∀ t ∈ Icc a b, d ≤ c*t)
    {v : ℝ} (hv : v ∈ Icc a b) :
    |kernel deriv (c*v) - chordAt a b (kernel deriv (c*a)) (kernel deriv (c*b)) v| ≤
      cellError deriv d Y a b := by
  have hp (t : ℝ) (ht : t ∈ Icc a b) : 0 < 1 + c*t := by linarith [hc t ht]
  have hk : 0 ≤ curvature deriv d := by unfold curvature; split <;> positivity
  let f := fun t => kernel deriv (c*t)
  let f' := fun t => kerD deriv (c*t) * c
  let f'' := fun t => kerDD deriv (c*t) * c * c
  have h₁ (t) (ht : t ∈ Icc a b) : HasDerivAt f (f' t) t := by
    have h := (kernel_D deriv (hp t ht)).comp t ((hasDerivAt_id' t).const_mul c)
    rw [mul_one] at h
    exact h
  have h₂ (t) (ht : t ∈ Icc a b) : HasDerivAt f' (f'' t) t := by
    have h := ((kernel_DD deriv (hp t ht)).comp t ((hasDerivAt_id' t).const_mul c)).mul_const c
    rw [mul_one] at h
    exact h
  have h₃ (t) (ht : t ∈ Icc a b) : |f'' t| ≤ curvature deriv d * Y ^ 2 := by
    simp only [f'', abs_mul, mul_assoc]
    rw [← sq]
    exact mul_le_mul (curvature_bound deriv hd (hc t ht))
      (pow_le_pow_left₀ (abs_nonneg c) hY 2) (sq_nonneg _) hk
  exact (chord_error hab (by positivity) h₁ h₂ h₃ hv).trans_eq (by unfold cellError; ring)

end WeightedHilbert.RegularGrid
