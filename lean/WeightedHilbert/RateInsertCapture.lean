import WeightedHilbert.RateInsertIntervals

/-!
# A lower bound for the weight available to insertion

At an exterior point the part of the density beyond M radii has integral
at most 2W/M. Each remaining pole is within a factor of four of its
value at the midpoint of the containing interval. This estimate is
uniform over all configurations of the old sites.
-/
noncomputable section
namespace WeightedHilbert.Rate.Insert
open Insertion Set MeasureTheory

variable {X : State} {M : ℕ}

lemma outside_radius (i : X.I) {z : ℝ} (hz : z ∉ occupied X.family.x X.family.b) :
    X.family.b i ≤ |z - X.family.x i| :=
  le_of_not_gt fun h => hz ⟨i,h⟩

lemma outside_dist (i : X.I) {z : ℝ} (hz : z ∉ occupied X.family.x X.family.b) :
    0 < |z - X.family.x i| := (X.family.adm.pos i).trans_le (outside_radius i hz)

lemma compare_pole (i : X.I) {z y c : ℝ}
    (hz : z ∉ occupied X.family.x X.family.b) (hy : y ∉ occupied X.family.x X.family.b)
    (h : |y-X.family.x i| ≤ c*|z-X.family.x i|) :
    pole X.family.x X.family.m i z ≤ c^2 * pole X.family.x X.family.m i y := by
  have hz' := sq_pos_of_ne_zero (abs_pos.mp (outside_dist i hz))
  have hy' := sq_pos_of_ne_zero (abs_pos.mp (outside_dist i hy))
  rw [pole, pole, ← mul_div_assoc, div_le_div_iff₀ hz' hy']
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [mul_pow, sq_abs, sq_abs] at hs
  exact (mul_le_mul_of_nonneg_left hs (X.family.nn i)).trans_eq (by ring)

lemma compare_density {z y c : ℝ}
    (hz : z ∉ occupied X.family.x X.family.b) (hy : y ∉ occupied X.family.x X.family.b)
    (h : ∀ i, |y-X.family.x i| ≤ c*|z-X.family.x i|) :
    density X.family.x X.family.m z ≤ c^2 * density X.family.x X.family.m y := by
  rw [density, density, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => compare_pole i hz hy (h i))

def far (M : ℕ) (i : X.I) : Set ℝ :=
  Iic (X.family.x i - (M:ℝ)*X.family.b i) ∪ Ici (X.family.x i + (M:ℝ)*X.family.b i)

def tail (M : ℕ) (i : X.I) : ℝ → ℝ :=
  (far M i).indicator (pole X.family.x X.family.m i)

lemma tail_nn (M : ℕ) (i : X.I) (z : ℝ) : 0 ≤ tail M i z :=
  indicator_nonneg (fun _ _ => div_nonneg (X.family.nn i) (sq_nonneg _)) _

lemma tail_far (i : X.I) {z : ℝ} (hz : (M:ℝ)*X.family.b i ≤ |z-X.family.x i|) :
    tail M i z = pole X.family.x X.family.m i z := by
  apply indicator_of_mem
  have h := le_abs.mp hz
  rcases h with h|h
  · exact Or.inr (show X.family.x i + (M:ℝ) * X.family.b i ≤ z by linarith)
  · exact Or.inl (show z ≤ X.family.x i - (M:ℝ) * X.family.b i by linarith)

lemma tail_integral (hM : 1 ≤ M) (i : X.I) :
    Integrable (tail M i) ∧ (∫ z, tail M i z) = 2 / (M:ℝ) * (X.family.m i / X.family.b i) := by
  have hp : 0 < (M:ℝ) := by positivity
  have hr := mul_pos hp (X.family.adm.pos i)
  obtain ⟨h₁,e₁⟩ := left_pole (sub_lt_self (X.family.x i) hr) (X.family.m i)
  obtain ⟨h₂,e₂⟩ := right_pole (lt_add_of_pos_right (X.family.x i) hr) (X.family.m i)
  have hd : Disjoint (Iic (X.family.x i - (M:ℝ)*X.family.b i))
      (Ici (X.family.x i + (M:ℝ)*X.family.b i)) := by
    exact disjoint_left.mpr fun z h k => (show X.family.x i - (M:ℝ)*X.family.b i <
      X.family.x i + (M:ℝ)*X.family.b i by linarith).not_ge (le_trans k h)
  have hfar : MeasurableSet (far M i) := measurableSet_Iic.union measurableSet_Ici
  refine ⟨(integrableOn_union.mpr ⟨h₁,h₂⟩).integrable_indicator hfar,?_⟩
  rw [tail, integral_indicator hfar, far]
  unfold pole
  rw [setIntegral_union hd measurableSet_Ici h₁ h₂,
    e₁, e₂, sub_sub_cancel, add_sub_cancel_left]
  ring

namespace Piece

def slab (s : Piece X M) : ℝ → ℝ :=
  s.interior.indicator (fun _ => 4 * density X.family.x X.family.m s.midpoint)

lemma slab_nn (s : Piece X M) (z : ℝ) : 0 ≤ s.slab z :=
  indicator_nonneg (fun _ _ => mul_nonneg (by norm_num) (density_nonneg _ X.family.nn _)) _

lemma slab_integral (s : Piece X M) :
    Integrable s.slab ∧ (∫ z, s.slab z) = 4 * (s.len * density X.family.x X.family.m s.midpoint) := by
  refine ⟨(integrableOn_const (measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo,?_⟩
  rw [slab, interior, integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr s.facts.2.1.le), smul_eq_mul, len]
  ring

lemma pole_bound (s : Piece X M) {z : ℝ} (hz : z ∉ marks X M) (hs : z ∈ s.interior)
    (i : X.I) :
    pole X.family.x X.family.m i z ≤
      tail M i z + 4 * pole X.family.x X.family.m i s.midpoint := by
  by_cases hf : (M:ℝ) * X.family.b i ≤ |z-X.family.x i|
  · rw [tail_far i hf]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (div_nonneg (X.family.nn i)
      (sq_nonneg _)))
  obtain ⟨u,hu,v,hv,huv,hb⟩ := bracket i hz (not_le.mp hf)
  obtain ⟨hu',hv'⟩ := restrict hu hv hs huv
  have hrad := outside_radius i (s.outside hs)
  have hd : |s.midpoint - z| ≤ X.family.b i := by
    obtain ⟨hm₁,hm₂⟩ := s.midpoint_mem
    obtain ⟨hz₁,hz₂⟩ := hs
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have he : |s.midpoint-X.family.x i| ≤ 2*|z-X.family.x i| := by
    linarith only [abs_sub_le s.midpoint z (X.family.x i),hd,hrad]
  apply le_trans _ (le_add_of_nonneg_left (tail_nn M i z))
  simpa only [show (2:ℝ)^2 = 4 by norm_num] using compare_pole i (s.outside hs) (s.outside s.midpoint_mem) he

end Piece

lemma major (hM : 1 ≤ M) {z : ℝ} (hz : z ∉ marks X M) :
    X.family.balance 0 z ≤
      (∑ i, tail M (X := X) i z) + ∑ s : Piece X M, s.slab z := by
  have ht := Finset.sum_nonneg (s := Finset.univ) (fun i _ => tail_nn M (X := X) i z)
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun s _ => Piece.slab_nn (X := X) (M := M) s z)
  by_cases ho : z ∈ occupied X.family.x X.family.b
  · rw [X.family.balance_in _ ho, neg_zero]
    exact add_nonneg ht hs
  rw [X.family.balance_out _ ho, density]
  by_cases hp : ∃ s : Piece X M, z ∈ s.interior
  · obtain ⟨s,hh⟩ := hp
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => s.pole_bound hz hh i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    apply h.trans
    apply add_le_add le_rfl
    refine le_trans ?_ (Finset.single_le_sum (fun t _ => Piece.slab_nn t z) (Finset.mem_univ s))
    rw [Piece.slab, indicator_of_mem hh, density]
  apply le_trans _ (le_add_of_nonneg_right hs)
  apply Finset.sum_le_sum
  intro i _
  apply le_of_eq
  symm
  apply tail_far
  apply le_of_not_gt
  intro he
  obtain ⟨u,hu,v,hv,huv,_⟩ := bracket i hz he
  exact hp (has_piece hM hz ho hu hv huv)

lemma capture (X : State) (hM : 1 ≤ M) :
    X.V ≤ 2 / (M:ℝ) * wt X + 4 *
      ∑ s : Piece X M, s.len * density X.family.x X.family.m s.midpoint := by
  have ht : ∀ i ∈ Finset.univ, Integrable (tail M (X := X) i) :=
    fun i _ => (tail_integral hM i).1
  have hs : ∀ s ∈ Finset.univ, Integrable (Piece.slab (X := X) (M := M) s) :=
    fun s _ => s.slab_integral.1
  have h₁ := integrable_finset_sum Finset.univ ht
  have h₂ := integrable_finset_sum Finset.univ hs
  have hh : ∀ᵐ z : ℝ, z ∉ (↑(marks X M) : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp ((marks X M).measure_zero volume)
  have h := integral_mono_ae (X.family.integrable_balance 0) (h₁.add h₂)
    (hh.mono fun _ hz => major hM hz)
  change (∫ z, X.family.balance 0 z) ≤ ∫ z, (∑ i, tail M (X := X) i z) +
    ∑ s : Piece X M, s.slab z at h
  rw [X.family.integral_balance, zero_mul, sub_zero, integral_add h₁ h₂,
    integral_finset_sum Finset.univ ht, integral_finset_sum Finset.univ hs] at h
  simpa only [wt, weight, State.V, fun i => (tail_integral hM (X := X) i).2,
    fun s => (Piece.slab_integral (X := X) (M := M) s).2, Finset.mul_sum] using h

end WeightedHilbert.Rate.Insert
