import WeightedHilbert.BearingArgIntegrability

/-!
# The inverse Möbius substitution

Use the coordinate w = (p-z)⁻¹ - (p-q)⁻¹. Thus (q-p)w = (z-q)/(z-p),
and the second pole is at w = 0. The correction for the nearer pole
is even in w, so it will disappear upon reflection.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators Classical
namespace WeightedHilbert.Bearing

namespace Argument
open Phase

def pull (p a : ℝ) (h : ℝ → ℝ) (w : ℝ) := h (p-(a+w)⁻¹) / (a+w)^2

theorem pull_integral (p a : ℝ) {h : ℝ → ℝ} (hh : Integrable h) :
    Integrable (pull p a h) ∧ (∫ w, pull p a h w) = ∫ z, h z := by
  obtain ⟨hi,he⟩ := mobius_integral 0 (hh.comp_add_left p)
  simp only [mobius,zero_sub,inv_neg,sub_zero,← sub_eq_add_neg] at hi he
  refine ⟨hi.comp_add_left a,?_⟩
  exact (integral_add_left_eq_self (fun s : ℝ => h (p-s⁻¹)/s^2) a).trans
    (he.trans (integral_add_left_eq_self h p))

lemma ratio {p q z : ℝ} (hpq : p < q) (hp : z ≠ p) :
    (q-p)*(mobius p z - mobius p q) = (z-q)/(z-p) := by
  unfold mobius
  rw [← neg_sub z p,← neg_sub q p,inv_neg,inv_neg]
  field_simp [sub_ne_zero.mpr hp,(sub_pos.mpr hpq).ne']
  ring

lemma pull_kernel {p q z : ℝ} (hpq : p < q) (hp : z ≠ p) (hq : z ≠ q) :
    kernel p q z / (mobius p z)^2 = 1 / (mobius p z - mobius p q) := by
  have hn : mobius p z - mobius p q = (z-q)/(z-p)/(q-p) :=
    (eq_div_iff (sub_pos.mpr hpq).ne').mpr (by rw [mul_comm,ratio hpq hp])
  rw [kernel_eq hp hq,hn,mobius,← neg_sub z p,inv_neg]
  field_simp [sub_ne_zero.mpr hp,sub_ne_zero.mpr hq,(sub_pos.mpr hpq).ne']

def correction (m n d w : ℝ) : ℝ :=
  if 1 < (d*w)^2 then 0 else Real.log (m/n*(d*w)^2)

lemma correction_even (m n d w : ℝ) :
    correction m n d (-w) = correction m n d w := by
  simp only [correction,mul_neg,neg_sq]

variable {ι : Type} [Fintype ι] {x : ι → ℝ} {u : ι → ℂ} {r : ℝ} {i j : ι}

lemma logPart_diff {z : ℝ} (hi : u i ≠ 0) (hj : u j ≠ 0)
    (hp : z ≠ x i) (hq : z ≠ x j) :
    logPart x u r j z = logPart x u r i z +
      Real.log (mass u i/mass u j*((z-x j)/(z-x i))^2) := by
  have h₁ : 0 < pole x (mass u) i z :=
    div_pos (Complex.normSq_pos.mpr hi) (sq_pos_of_ne_zero (sub_ne_zero.mpr hp))
  have h₂ : 0 < pole x (mass u) j z :=
    div_pos (Complex.normSq_pos.mpr hj) (sq_pos_of_ne_zero (sub_ne_zero.mpr hq))
  have hs : 0 < r^2 + density x (mass u) z := by
    refine add_pos_of_nonneg_of_pos (sq_nonneg _) (h₁.trans_le ?_)
    exact Finset.single_le_sum (f := fun k => pole x (mass u) k z)
      (fun k _ => div_nonneg (mass_nonneg u k) (sq_nonneg _)) (Finset.mem_univ i)
  have he : mass u i/mass u j*((z-x j)/(z-x i))^2 =
      pole x (mass u) i z / pole x (mass u) j z := by
    unfold pole
    rw [div_pow,div_div_div_comm,div_div_eq_mul_div]
    ring
  rw [logPart,logPart,he,Real.log_div hs.ne' h₂.ne',Real.log_div hs.ne' h₁.ne',
    Real.log_div h₁.ne' h₂.ne']
  ring

lemma near_eq {z : ℝ} (hpq : x i < x j) (hi : u i ≠ 0) (hj : u j ≠ 0)
    (hp : z ≠ x i) (hq : z ≠ x j) :
    near (x i) (x j) (logPart x u r i) (logPart x u r j) z =
      logPart x u r i z + correction (mass u i) (mass u j) (x j-x i)
        (mobius (x i) z - mobius (x i) (x j)) := by
  have h : 1 < ((z-x j)/(z-x i))^2 ↔ z < (x i+x j)/2 := by
    rw [div_pow,lt_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hp)),one_mul,nearer hpq]
  simp only [near,correction,ratio hpq hp,h]
  split_ifs
  · exact (add_zero _).symm
  · exact logPart_diff hi hj hp hq

end Argument

end WeightedHilbert.Bearing
