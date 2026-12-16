import WeightedHilbert.Foundation
import WeightedHilbert.Stopping

/-!
# The stopping rule and the probability estimate in Section 5

A visit is specified by its distance and its positive passing exponent.
The finite probability calculation is independent of the real line. We
apply it off the finitely many points and midpoints of the configuration.
-/
noncomputable section
open MeasureTheory Set Filter
namespace WeightedHilbert.Stopping

variable {ι : Type}

/-- The negative logarithm of the chance of stopping at a particular site. -/
def charge (s : Finset ι) (d a : ι → ℝ) (j : ι) : ℝ :=
  F (a j) + ∑ i ∈ s, if d i < d j then a i else 0

lemma exp_neg_F {u : ℝ} (hu : 0 < u) :
    Real.exp (-F u) = 1 - Real.exp (-u) := by
  have hpos : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
  rw [F, neg_neg, Real.exp_log hpos]

lemma stop_probability (s : Finset ι) (d a : ι → ℝ) {j : ι} (hj : 0 < a j) :
    Real.exp (-charge s d a j) =
      (1 - Real.exp (-a j)) * ∏ i ∈ s with d i < d j, Real.exp (-a i) := by
  rw [charge, neg_add, Real.exp_add, exp_neg_F hj, ← Finset.sum_filter,
    ← Finset.sum_neg_distrib, Real.exp_sum]

/-- The last term is the probability of passing the entire set. -/
theorem total_probability (s : Finset ι) (d a : ι → ℝ) (hd : Function.Injective d)
    (ha : ∀ i, 0 < a i) :
    (∑ i ∈ s, Real.exp (-charge s d a i)) + Real.exp (-(∑ i ∈ s, a i)) = 1 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · simp [hs]
    obtain ⟨j, hj, hmax⟩ := s.exists_max_image d hs
    have ht := ih (s.erase j) (Finset.erase_ssubset hj)
    have hold : (∑ i ∈ s.erase j, Real.exp (-charge s d a i)) =
        ∑ i ∈ s.erase j, Real.exp (-charge (s.erase j) d a i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hij := hmax i (Finset.mem_of_mem_erase hi)
      unfold charge
      rw [← Finset.add_sum_erase s (fun t => if d t < d i then a t else 0) hj,
        if_neg (not_lt.mpr hij), zero_add]
    have hlast : charge s d a j = F (a j) + ∑ i ∈ s.erase j, a i := by
      unfold charge
      rw [← Finset.add_sum_erase s (fun t => if d t < d j then a t else 0) hj,
        if_neg (lt_irrefl _), zero_add]
      congr 1
      refine Finset.sum_congr rfl fun i hi => if_pos ?_
      exact lt_of_le_of_ne (hmax i (Finset.mem_of_mem_erase hi))
        (fun h => (Finset.mem_erase.mp hi).1 (hd h))
    rw [← Finset.add_sum_erase s (fun i => Real.exp (-charge s d a i)) hj,
      hold, hlast, neg_add, Real.exp_add, exp_neg_F (ha j),
      ← Finset.add_sum_erase s a hj, neg_add, Real.exp_add]
    linarith

/-- The tangent bound for the logarithm, including zero densities. -/
lemma entropy_term {d S : ℝ} (hd : 0 ≤ d) (hS : d ≤ S) (c : ℝ) :
    d * Real.log S - phi d ≤ d * c + (S * Real.exp (-c) - d) := by
  rcases hd.eq_or_lt with rfl | hd
  · simpa [phi] using mul_nonneg hS (Real.exp_pos (-c)).le
  have hs := hd.trans_le hS
  have hpos := mul_pos hs (Real.exp_pos (-c))
  have h := Real.log_le_sub_one_of_pos (div_pos hpos hd)
  rw [Real.log_div hpos.ne' hd.ne', Real.log_mul hs.ne' (Real.exp_pos _).ne',
    Real.log_exp] at h
  have hh := mul_le_mul_of_nonneg_left h hd.le
  rw [mul_sub d (_ / d), mul_div_cancel₀ _ hd.ne'] at hh
  unfold phi
  linarith

variable [Fintype ι]

theorem entropy_le_cost (d c : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hc : (∑ i, Real.exp (-c i)) ≤ 1) :
    phi (∑ i, d i) - ∑ i, phi (d i) ≤ ∑ i, d i * c i := by
  have hdS (i : ι) : d i ≤ ∑ j, d j :=
    Finset.single_le_sum (f := d) (fun j _ => hd j) (Finset.mem_univ i)
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => entropy_term (hd i) (hdS i) (c i))
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  have hh := mul_le_mul_of_nonneg_left hc (Finset.sum_nonneg (s := Finset.univ) (fun i _ => hd i))
  change (∑ i, d i) * Real.log (∑ i, d i) - ∑ i, phi (d i) ≤ _
  linarith

lemma ae_distinct {x : ι → ℝ} (hx : Function.Injective x) :
    ∀ᵐ y : ℝ, Function.Injective (fun i => |y - x i|) ∧ ∀ i, y ≠ x i := by
  classical
  have hpair : ∀ᵐ y : ℝ, ∀ i j, y ≠ (x i + x j) / 2 := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    rw [ae_iff]
    simp
  filter_upwards [hpair] with y hy
  constructor
  · intro i j hij
    rcases abs_eq_abs.mp hij with he|he
    · exact hx (by linarith)
    · exact (hy i j (by linarith)).elim
  · intro i he
    exact hy i i (by linarith)

/-- Pointwise Jensen estimate with arbitrary real costs, in exponential form. -/
theorem schur_pointwise (x m C : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (y : ℝ)
    (hc : (∑ i, Real.exp (-C i)) ≤ 1) :
    entropy x m 0 y ≤ ∑ i, m i * (C i / (y-x i)^2) := by
  have hp (i : ι) : 0 ≤ pole x m i y := div_nonneg (hm i) (sq_nonneg _)
  unfold entropy
  rw [zero_add, show phi 0 = 0 by simp [phi], sub_zero]
  refine (entropy_le_cost (fun i => pole x m i y) C hp hc).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold pole
  ring

/-- The Schur estimate after integration, using only nonnegative masses. -/
theorem schur (x m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (C : ι → ℝ → ℝ)
    (hE : Integrable (entropy x m 0))
    (hC : ∀ᵐ y : ℝ, (∑ i, Real.exp (-C i y)) ≤ 1)
    (hI : ∀ i, Integrable (fun y => C i y / (y-x i)^2)) :
    2 * Real.pi * energy x m 0 ≤ ∑ i, m i * ∫ y : ℝ, C i y / (y - x i)^2 := by
  let f := fun i y => m i * (C i y / (y-x i)^2)
  have hf (i : ι) (_ : i ∈ Finset.univ) : Integrable (f i) := (hI i).const_mul (m i)
  have hbound : entropy x m 0 ≤ᶠ[ae volume] (fun y => ∑ i, f i y) := by
    filter_upwards [hC] with y hy
    exact schur_pointwise x m (fun i => C i y) hm y hy
  have h := integral_mono_ae hE (integrable_finset_sum Finset.univ hf) hbound
  rw [integral_finset_sum Finset.univ hf] at h
  rw [energy, mul_div_cancel₀ _ (show (2:ℝ)*Real.pi ≠ 0 by positivity)]
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  exact integral_const_mul (m i) (fun y => C i y / (y-x i)^2)

/-- The zero-measure exceptional set allows arbitrary values at ties. -/
lemma stopping_subprobability {x : ι → ℝ} (hx : Function.Injective x)
    (a : ι → ℝ → ℝ) (ha : ∀ i y, y ≠ x i → 0 < a i y) :
    ∀ᵐ y : ℝ, (∑ i, Real.exp (-charge Finset.univ (fun j => |y - x j|)
      (fun j => a j y) i)) ≤ 1 := by
  filter_upwards [ae_distinct hx] with y hy
  have h := total_probability Finset.univ _ (fun i => a i y)
    hy.1 (fun i => ha i y (hy.2 i))
  exact le_trans (le_add_of_nonneg_right (Real.exp_pos _).le) h.le

end WeightedHilbert.Stopping
