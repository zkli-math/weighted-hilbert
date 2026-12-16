import WeightedHilbert.AlgebraicEigen
import WeightedHilbert.RegularMass

/-!
# The supporting lines at the two active lengths

The normalization Qv = 1 removes the arbitrary phase. A vector in
the kernel of the maximizing residual is a scalar multiple of v, which
determines its sum. Comparing the value at v for another parameter
then gives a supporting line by one square.
-/
noncomputable section
open ComplexConjugate
namespace WeightedHilbert.Mixture
open Regular

variable {n : ℕ} {a t : ℝ}

def vector (n : ℕ) (t : ℝ) : Fin n → ℂ := by
  classical
  exact if h : ∃ v, Q n t (curve n t) v = 1 then h.choose else 0

def total (n : ℕ) (t : ℝ) := ∑ i, mass (vector n t) i

/-- The slope of the supporting line, with the normalization of the paper. -/
def speed (n : ℕ) (t : ℝ) : ℝ :=
  (diag n (vector n t) - ((n:ℝ) + 1)) / total n t

theorem solves (hn : n = 42 ∨ n = 43) (ht : TestPoint t) :
    Q n t (curve n t) (vector n t) = 1 := by
  have h := (Q_solve (by omega : 33 ≤ n) (by omega) ht).exists
  rw [regularLevel,if_pos hn] at h
  unfold vector
  rw [dif_pos h]
  exact h.choose_spec

theorem solves' (hn : n = 42 ∨ n = 43) (ht : TestPoint t) :
    Q n t (regularLevel n t) (vector n t) = 1 := by
  rw [regularLevel,if_pos hn]
  exact solves hn ht

theorem total_pos (hn : n = 42 ∨ n = 43) (ht : TestPoint t) : 0 < total n t := by
  have hv := Q_masses_pos (by omega : 33 ≤ n) (by omega) ht (solves' hn ht)
  haveI : NeZero n := ⟨by omega⟩
  exact Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty

theorem sum_vector (hn : n = 42 ∨ n = 43) (ht : TestPoint t) :
    ∑ i, vector n t i = (t:ℂ)*((n:ℂ)+1) := by
  obtain ⟨u,hu,hk⟩ := Algebraic.curve_kernel (by omega : 0 < n) t
  let z := (∑ i, u i) / ((t:ℂ) * ((n:ℂ)+1))
  have hz : Q n t (curve n t) u = z • (1 : Fin n → ℂ) := by
    funext i
    have hi := congrFun hk i
    rw [Algebraic.residual_apply,Pi.zero_apply,sub_eq_zero] at hi
    rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    change _ = (∑ i, u i) / _
    rw [← hi,Q_apply,Complex.ofReal_sub,Complex.ofReal_mul]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold Algebraic.entry; ring
  have hinj := Q_injective (by omega : 33 ≤ n) (by omega) ht
  rw [regularLevel,if_pos hn] at hinj
  have he : u = z • vector n t := hinj (by rw [hz,map_smul,solves hn ht])
  have hnz : z ≠ 0 := by
    intro h
    exact hu (he.trans (by rw [h,zero_smul]))
  have hd : (t:ℂ) * ((n:ℂ)+1) ≠ 0 := by
    exact_mod_cast (show t * ((n:ℝ)+1) ≠ 0 from (mul_pos ht.pos (by positivity)).ne')
  apply mul_left_cancel₀ hnz
  calc
    _ = ∑ i, u i := by rw [he]; simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    _ = _ := (div_mul_cancel₀ _ hd).symm

theorem value_at (hn : n = 42 ∨ n = 43) (ht : TestPoint t) :
    curve n t * total n t =
      H (grid n) (vector n t) + t * diag n (vector n t) + t * ((n:ℝ)+1) := by
  have hv := Q_value t (curve n t) (vector n t)
  rw [solves hn ht] at hv
  simp only [Pi.one_apply,mul_one,← map_sum,sum_vector hn ht,Complex.conj_re,sub_mul,
    Finset.sum_sub_distrib,← Finset.mul_sum,mul_assoc] at hv
  have hr : ((t:ℂ)*((n:ℂ)+1)).re = t*((n:ℝ)+1) := by simp
  rw [hr] at hv
  unfold total diag
  linarith only [hv]

/-- Test the other curve at the maximizing vector for t. -/
theorem support_strict (hn : n = 42 ∨ n = 43) (ht : TestPoint t) (ha : 0 < a)
    (hne : a ≠ t) :
    curve n t + (a-t) * speed n t < curve n a := by
  have hs := modelBound_curve (by omega : 0 < n) a (vector n t)
  rw [model,sum_vector hn ht,Complex.normSq_mul,Complex.normSq_ofReal] at hs
  have hn' : Complex.normSq ((n : ℂ)+1) = ((n : ℝ)+1)^2 := by
    rw [Complex.normSq_apply]
    simp
    ring
  rw [hn'] at hs
  have hd : t*t*((n:ℝ)+1)^2 / (a*((n:ℝ)+1)) > (2*t-a)*((n:ℝ)+1) := by
    rw [gt_iff_lt,lt_div_iff₀ (by positivity)]
    nlinarith only [sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne)
      (show (n:ℝ)+1 ≠ 0 by positivity))]
  apply (mul_lt_mul_iff_left₀ (total_pos hn ht)).mp
  rw [add_mul,speed,mul_assoc,div_mul_cancel₀ _ (total_pos hn ht).ne',value_at hn ht]
  unfold total
  linarith only [hs,hd]

theorem support (hn : n = 42 ∨ n = 43) (ht : TestPoint t) (ha : 0 < a) :
    curve n t + (a-t) * speed n t ≤ curve n a := by
  by_cases he : a = t
  · simp [he]
  · exact (support_strict hn ht ha he).le

end WeightedHilbert.Mixture
