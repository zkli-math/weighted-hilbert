import WeightedHilbert.Progression
import WeightedHilbert.PencilBasic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope

/-!
# Convexity and attainment of the one-variable model

Here we prove that the homogeneous inequalities used in the arithmetic
certificates are equivalent to the ordinary maximum on the unit sphere.
The argument works at every positive length.
-/
noncomputable section
open Set
namespace WeightedHilbert

variable {n : ℕ} {t z : ℝ}

/-- Unit vectors for the sum-of-squares normalization of the paper. -/
def vectors (n : ℕ) : Set (Fin n → ℂ) := {u | ∑ i, mass u i = 1}

/-- The curve of equation (1.4). We use this definition for positive n. -/
def curve (n : ℕ) (t : ℝ) : ℝ := sSup (model n t '' vectors n)

theorem vectors_nonempty (hn : 0 < n) : (vectors n).Nonempty := by
  let j : Fin n := ⟨0, hn⟩
  refine ⟨fun i => if i = j then 1 else 0, ?_⟩
  simp [vectors, mass, apply_ite]

theorem vectors_compact (n : ℕ) : IsCompact (vectors n) := by
  have hc : Continuous (fun u : Fin n → ℂ => ∑ i, mass u i) := by
    unfold mass
    fun_prop
  have hb : IsCompact {u : Fin n → ℂ | ∀ i, u i ∈ Metric.closedBall (0 : ℂ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
  refine hb.of_isClosed_subset (isClosed_eq hc continuous_const) ?_
  intro u hu i
  change ∑ j, mass u j = 1 at hu
  have hi : mass u i ≤ 1 := (Finset.single_le_sum (f := mass u)
    (fun j _ => mass_nonneg u j) (Finset.mem_univ i)).trans_eq hu
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [mass, Complex.normSq_eq_norm_sq] at hi
  nlinarith [norm_nonneg (u i)]

theorem model_continuous (n : ℕ) (t : ℝ) : Continuous (model n t) := by
  unfold model diag H cForm mass
  fun_prop

theorem curve_attained (hn : 0 < n) (t : ℝ) :
    ∃ u ∈ vectors n, curve n t = model n t u ∧ ∀ v ∈ vectors n, model n t v ≤ curve n t := by
  obtain ⟨u, hu, hm⟩ := (vectors_compact n).exists_isMaxOn (vectors_nonempty hn)
    (model_continuous n t).continuousOn
  have h : IsGreatest (model n t '' vectors n) (model n t u) := by
    refine ⟨⟨u,hu,rfl⟩, ?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hm hv
  exact ⟨u,hu,h.csSup_eq,fun v hv => by rw [curve, h.csSup_eq]; exact hm hv⟩

theorem model_mul (n : ℕ) (t : ℝ) (u : Fin n → ℂ) (w : ℂ) :
    model n t (fun i => w * u i) = Complex.normSq w * model n t u := by
  have hd : diag n (fun i => w * u i) = Complex.normSq w * diag n u := by
    unfold diag
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mass_mul]; ring
  rw [model, model, hd, H_mul, ← Finset.mul_sum, Complex.normSq_mul]
  ring

theorem mass_sum_pos {u : Fin n → ℂ} (hu : u ≠ 0) : 0 < ∑ i, mass u i := by
  obtain ⟨i, hi⟩ := exists_mass_pos hu
  exact Finset.sum_pos' (fun j _ => mass_nonneg u j) ⟨i, Finset.mem_univ _, hi⟩

theorem modelBound_curve (hn : 0 < n) (t : ℝ) : ModelBound n t (curve n t) := by
  intro u
  by_cases hu : u = 0
  · simp [hu]
  let S := ∑ i, mass u i
  have hS : 0 < S := mass_sum_pos hu
  let w : ℂ := (Real.sqrt S : ℂ)⁻¹
  have hw : Complex.normSq w = S⁻¹ := by
    simp [w, ← sq, Real.sq_sqrt hS.le]
  have he : (fun i => w * u i) ∈ vectors n := by
    change ∑ i, mass (fun j => w * u j) i = 1
    simp only [mass_mul, ← Finset.mul_sum, hw]
    exact inv_mul_cancel₀ hS.ne'
  obtain ⟨_, _, _, h⟩ := curve_attained hn t
  have hv := h _ he
  rw [model_mul, hw] at hv
  have ht := (inv_mul_le_iff₀ hS).mp hv
  exact ht.trans_eq (mul_comm _ _)

theorem modelBound_iff (hn : 0 < n) : ModelBound n t z ↔ curve n t ≤ z := by
  constructor
  · intro h
    obtain ⟨u,hu,hz,_⟩ := curve_attained hn t
    change ∑ i, mass u i = 1 at hu
    rw [hz]
    simpa only [hu,mul_one] using h u
  · intro h u
    exact (modelBound_curve hn t u).trans
      (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun i _ => mass_nonneg u i))

theorem strict_curve_lt (hn : 0 < n) (h : Pencil.Strict n t z) : curve n t < z := by
  obtain ⟨u,hu,hz,_⟩ := curve_attained hn t
  change ∑ i, mass u i = 1 at hu
  have hne : u ≠ 0 := by intro h0; simp [h0] at hu
  rw [hz]
  simpa only [hu,mul_one] using h u hne

theorem exceeds_lt_curve (hn : 0 < n) (h : Pencil.Exceeds n t z) : z < curve n t := by
  obtain ⟨u,hu⟩ := h
  by_contra! hle
  exact hu.not_ge ((modelBound_iff hn).mpr hle u)

/-- The contribution of the reciprocal term to convexity is one square. -/
theorem affine_reciprocal_convex (A B C : ℝ) (hC : 0 ≤ C) :
    ConvexOn ℝ (Ioi (0:ℝ)) (fun t => A + t*B + C/t) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy p q hp hq hpq
  have hxy := (convex_Ioi (𝕜 := ℝ) (0:ℝ)) hx hy hp hq hpq
  change 0 < x at hx
  change 0 < y at hy
  change 0 < p*x+q*y at hxy
  simp only [smul_eq_mul]
  have he : p*(A+x*B+C/x) + q*(A+y*B+C/y) - (A+(p*x+q*y)*B+C/(p*x+q*y)) =
      C*p*q*(x-y)^2/(x*y*(p*x+q*y)) := by
    field_simp
    rw [show p = 1-q by linarith]
    ring
  rw [← sub_nonneg, he]
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hp) hq) (sq_nonneg _))
    (mul_pos (mul_pos hx hy) hxy).le

theorem model_convex (n : ℕ) (u : Fin n → ℂ) :
    ConvexOn ℝ (Ioi (0:ℝ)) (fun t => model n t u) := by
  have hd : 0 ≤ Complex.normSq (∑ i, u i) / ((n:ℝ) + 1) :=
    div_nonneg (Complex.normSq_nonneg _) (by positivity)
  convert affine_reciprocal_convex (H (grid n) u) (diag n u) _ hd using 1
  ext t
  unfold model
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem curve_convex (hn : 0 < n) : ConvexOn ℝ (Ioi 0) (curve n) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy p q hp hq hpq
  obtain ⟨u,hu,he,_⟩ := curve_attained hn (p • x + q • y)
  obtain ⟨_,_,_,lx⟩ := curve_attained hn x
  obtain ⟨_,_,_,ly⟩ := curve_attained hn y
  rw [he]
  have h := (model_convex n u).2 hx hy hp hq hpq
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (lx u hu) hp)
    (mul_le_mul_of_nonneg_left (ly u hu) hq))

theorem curve_continuous (hn : 0 < n) : ContinuousOn (curve n) (Ioi 0) :=
  (curve_convex hn).continuousOn isOpen_Ioi

end WeightedHilbert
