import WeightedHilbert.RegularChangesSmooth

/-!
# The two tests on a regular gap

Equation (8.10) follows by subtracting the saving on the reverse ray
and integrating the differential bound. The result is used both at
u = 1 and at all intermediate u.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.RegularChanges
open Stopping Strings Regular

variable {n : ℕ} {v : Fin n → ℂ} {D : ℝ} {i j : Fin n}

/-- Exact change in the backward passing cost. -/
lemma backward_change (hmax : IsPhaseMax (grid n) 1 v) (hm : ∀ i, 0 < mass v i)
    (D : ℝ) (i : Fin n) (q : ℝ) {y : ℝ} (hy : 0 < y) :
    backward (k (ray (mass v) D i) q) y =
      backward (K (mass v) i) y - ell q * backward (R (mass v) i) y := by
  have hk := backward_int (K_int hmax hm i) hy
  have hr := backward_int ((R_int hmax hm i).const_mul (ell q)) hy
  have he : (fun t => k (ray (mass v) D i) q t / (1-y*t)^2) =
      fun t => K (mass v) i t / (1-y*t)^2 - (ell q*R (mass v) i t) / (1-y*t)^2 := by
    funext t
    exact sub_div _ _ _
  unfold backward
  rw [he, integral_sub hk hr]
  simp only [mul_div_assoc, integral_const_mul]

lemma B_change (hmax : IsPhaseMax (grid n) 1 v) (hm : ∀ i, 0 < mass v i)
    (D : ℝ) (hij : i.val + 1 = j.val) {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    B (ray (mass v) D j) (ray (mass v) D j.rev) (q*u) q =
      P (mass v) D i (q*u) - (1-q)*u*backward (R (mass v) j.rev) (q*u) := by
  have hqu := mul_pos hq hu
  have hj : J (ray (mass v) D j) (ray (mass v) D j.rev) (q*u) q =
      J₀ (mass v) j (q*u) - ell q * backward (R (mass v) j.rev) (q*u) := by
    change forward (K (mass v) j) (q*u) +
      backward (k (ray (mass v) D j.rev) q) (q*u) =
      forward (K (mass v) j) (q*u) + backward (K (mass v) j.rev) (q*u) - _
    rw [backward_change hmax hm _ _ _ hqu]
    ring
  have he : q*u*ell q = (1-q)*u := by
    unfold ell
    field_simp
  rw [P_next (mass v) D hij hqu, B, B, hj, J_one, mul_sub, ← mul_assoc, he]
  ring

/-- The full gain in (8.10), including the endpoint u = 1. -/
theorem gain (hmax : IsPhaseMax (grid n) 1 v) (hm : ∀ i, 0 < mass v i)
    (hij : i.val + 1 = j.val) (hs : Smooth (mass v) D i j)
    {q u : ℝ} (hq : q ∈ Icc η 1) (hu : u ∈ Ioc (0 : ℝ) 1) :
    B (ray (mass v) D j) (ray (mass v) D j.rev) (q*u) q ≤
      P (mass v) D i u - 1/1000000 * (1-q) * u := by
  rw [B_change hmax hm D hij (ratio hq).1 hu.1]
  have h := smooth_lower (P_continuous hmax hm D i) (R_int hmax hm j.rev) hm hs hq hu
  linarith only [h]

theorem first_slide (hmax : IsPhaseMax (grid n) 1 v) (hm : ∀ i, 0 < mass v i)
    (hij : i.val + 1 = j.val) (hs : Smooth (mass v) D i j)
    {p q : ℝ} (hp : p ∈ Icc η 1) (hq : q ∈ Icc η 1) :
    First (ray (mass v) D i) (ray (mass v) D j) (ray (mass v) D j.rev) p q ∧
    Slide (ray (mass v) D i) (ray (mass v) D j) (ray (mass v) D j.rev) p q := by
  have hb (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) :
      B (ray (mass v) D j) (ray (mass v) D j.rev) (q*u) q ≤ P (mass v) D i u := by
    have h := mul_nonneg (sub_nonneg.mpr hq.2) hu.1.le
    linarith only [gain hmax hm hij hs hq hu, h]
  constructor
  · have h₁ := hb 1 ⟨zero_lt_one, le_rfl⟩
    rw [mul_one] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ (ratio hp).1.le
    have h₃ := mul_le_mul_of_nonneg_right hs.price.le (sub_nonneg.mpr hp.2)
    rw [First, ray_T]
    linarith only [cost_change hmax hm D i hp, h₂, h₃, hp.2]
  · intro u hu _
    exact ⟨u, ⟨w_le (ratio hp) hu, le_rfl⟩,
      mul_le_mul_of_nonneg_left (hb u ⟨hu.1, hu.2.le⟩) (sub_nonneg.mpr hu.2.le)⟩

/-- Keeping the room from both the stopping and the passing cost.
This estimate remains valid even if neither spacing equals the gap. -/
theorem first_room (hmax : IsPhaseMax (grid n) 1 v) (hm : ∀ i, 0 < mass v i)
    (hij : i.val + 1 = j.val) (hs : Smooth (mass v) D i j)
    {p q : ℝ} (hp : p ∈ Icc η 1) (hq : q ∈ Icc η 1) :
    A (ray (mass v) D i) p + p * B (ray (mass v) D j) (ray (mass v) D j.rev) q q ≤
      (ray (mass v) D i).T - 1/1000000 * (1-min p q) := by
  have h := gain hmax hm hij hs hq (u := 1) ⟨zero_lt_one,le_rfl⟩
  rw [mul_one,mul_one] at h
  have h₁ := mul_le_mul_of_nonneg_left h (ratio hp).1.le
  have h₂ := mul_le_mul_of_nonneg_right hs.price.le (sub_nonneg.mpr hp.2)
  have h₃ : p*q ≤ min p q := le_min
    (mul_le_of_le_one_right (ratio hp).1.le hq.2) (mul_le_of_le_one_left (ratio hq).1.le hp.2)
  rw [ray_T]
  linarith only [cost_change hmax hm D i hp,h₁,h₂,h₃]

lemma good (hmax : IsPhaseMax (grid n) 1 v) (hm : ∀ i, 0 < mass v i)
    (hD : 0 < D) (i : Fin n)
    (hs : ∀ j : Fin n, i.val + 1 = j.val → Smooth (mass v) D i j)
    {p : ℝ} (hp : p ∈ Icc η 1) : Good (ray (mass v) D i) p := by
  refine ⟨ratio hp, R_nonneg hm i, fun _ hv => k_pos hm D i hp hv,
    fun y hy => P_pos hm hD i hy.1, K_int hmax hm i,
    Integrable.aestronglyMeasurable (R_int hmax hm i),
    (cost_int_and_bound hmax hm D i hp).1, ?_, ?_⟩
  · change 0 ≤ allowance i
    unfold allowance
    split <;> norm_num
  · by_cases he : i.val + 1 = n
    · simp [ray, allowance, R, he]
    · let j : Fin n := ⟨i.val + 1, by omega⟩
      simp only [ray, allowance, if_neg he]
      exact (hs j rfl).saving.le

lemma slope (hmax : IsPhaseMax (grid n) 1 v) (hm : ∀ i, 0 < mass v i)
    (hD : 0 < D) (i : Fin n)
    (hs : ∀ j : Fin n, i.val + 1 = j.val → Smooth (mass v) D i j) :
    Slope (ray (mass v) D i) := by
  by_cases he : i.val + 1 = n
  · intro x y _ hxy _
    simp only [ray, allowance, if_pos he, P_last _ _ he]
    linarith [mul_le_mul_of_nonneg_right hxy hD.le]
  · let j : Fin n := ⟨i.val + 1, by omega⟩
    exact smooth_slope (P_continuous hmax hm D i) rfl (hs j rfl)

lemma outward {m : Fin n → ℝ} {E : Ends} (h : Common E D) (hi : i.val + 1 = n) :
    Outward E 0 (ray m D i) := by
  constructor
  · simp [ray, R, hi]
  · simp [ray, allowance, hi]
  · intro z hz
    exact (P_last m D hi z).trans (h.Z0 z hz).symm
  · rw [ray_T, P_last m D hi, h.M0]
    linarith

end WeightedHilbert.RegularChanges
