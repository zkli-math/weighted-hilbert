import Mathlib.Analysis.Calculus.Deriv.MeanValue
import WeightedHilbert.RegularMomentSmooth

/-!
# Upper and lower Taylor quadratics on an open cell

Two applications of the mean value theorem suffice. Neither endpoint
belongs to the differentiation domain.
-/
noncomputable section
open Set
namespace WeightedHilbert.RegularMoment

def tangent (z u d b v : ℝ) : ℝ := u + d*(v-z) + b/2*(v-z)^2

variable {l r z v : ℝ} {f d e : ℝ → ℝ}

private theorem secant (df : ∀ x ∈ Ioo l r, HasDerivAt f (d x) x)
    {x y : ℝ} (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) (h : x < y) :
    ∃ t ∈ Ioo x y, d t * (y - x) = f y - f x := by
  have hs : Icc x y ⊆ Ioo l r :=
    fun _ hw => ⟨hx.1.trans_le hw.1, hw.2.trans_lt hy.2⟩
  have hc : ContinuousOn f (Icc x y) :=
    fun w hw => (df w (hs hw)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f d h hc
    (fun w hw => df w (hs (Ioo_subset_Icc_self hw)))
  exact ⟨t,ht,(eq_div_iff (sub_pos.mpr h).ne').mp he⟩

theorem tangent_lower (df : ∀ x ∈ Ioo l r, HasDerivAt f (d x) x)
    (dd : ∀ x ∈ Ioo l r, HasDerivAt d (e x) x)
    {b : ℝ} (hb : ∀ x ∈ Ioo l r, b ≤ e x) (hz : z ∈ Ioo l r) (hv : v ∈ Ioo l r) :
    tangent z (f z) (d z) b v ≤ f v := by
  let F := fun x => f x - tangent z (f z) (d z) b x
  let D := fun x => d x - (d z + b*(x-z))
  have dF (x : ℝ) (hx : x ∈ Ioo l r) : HasDerivAt F (D x) x := by
    have ds := (hasDerivAt_id' x).sub_const z
    refine ((df x hx).fun_sub ((((ds.const_mul (d z)).const_add (f z)).fun_add
      ((ds.fun_pow 2).const_mul (b/2))))).congr_deriv ?_
    unfold D
    norm_num
    ring
  have dD (x : ℝ) (hx : x ∈ Ioo l r) :
      HasDerivAt D (e x - b) x := by
    refine ((dd x hx).fun_sub ((((hasDerivAt_id' x).sub_const z).const_mul b).const_add
      (d z))).congr_deriv ?_
    ring
  have inc {x y : ℝ} (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) (h : x < y) : D x ≤ D y := by
    obtain ⟨t,ht,eq⟩ := secant dD hx hy h
    have ht' : t ∈ Ioo l r := ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
    exact sub_nonneg.mp (eq ▸ mul_nonneg (sub_nonneg.mpr (hb _ ht')) (sub_nonneg.mpr h.le))
  have dz : D z = 0 := by simp [D]
  have fz : F z = 0 := by simp [F,tangent]
  suffices hh : 0 ≤ F v from sub_nonneg.mp hh
  rcases lt_trichotomy v z with h|h|h
  · obtain ⟨t,ht,eq⟩ := secant dF hv hz h
    have ht' : t ∈ Ioo l r := ⟨hv.1.trans ht.1, ht.2.trans hz.2⟩
    have ht0 : D t ≤ 0 := (inc ht' hz ht.2).trans_eq dz
    linarith only [eq, fz, mul_nonpos_of_nonpos_of_nonneg ht0 (sub_nonneg.mpr h.le)]
  · rw [h, fz]
  · obtain ⟨t,ht,eq⟩ := secant dF hz hv h
    have ht' : t ∈ Ioo l r := ⟨hz.1.trans ht.1, ht.2.trans hv.2⟩
    have ht0 : 0 ≤ D t := dz ▸ inc hz ht' ht.1
    linarith only [eq, fz, mul_nonneg ht0 (sub_nonneg.mpr h.le)]

theorem tangent_upper (df : ∀ x ∈ Ioo l r, HasDerivAt f (d x) x)
    (dd : ∀ x ∈ Ioo l r, HasDerivAt d (e x) x)
    {b : ℝ} (hb : ∀ x ∈ Ioo l r, e x ≤ b) (hz : z ∈ Ioo l r) (hv : v ∈ Ioo l r) :
    f v ≤ tangent z (f z) (d z) b v := by
  have hh := tangent_lower (f := -f) (d := -d) (e := -e)
    (fun x hx => (df x hx).neg) (fun x hx => (dd x hx).neg)
    (b := -b) (fun x hx => neg_le_neg (hb x hx)) hz hv
  simp only [Pi.neg_apply, tangent] at hh ⊢
  linarith

end WeightedHilbert.RegularMoment
