import WeightedHilbert.BearingData
import WeightedHilbert.InteriorBound

/-!
# Costs on the original configuration

Section 3 of the companion note. All sites enter the nearest
spacings throughout. An unusually small coefficient in a marked
block charges the weight of the whole block to the profile error.
This allows us to keep the surviving coefficients unchanged.
-/
noncomputable section
open Finset ComplexConjugate
open scoped Classical
namespace WeightedHilbert.Bearing.Polar
open Profile Strings

variable {m n : ℕ} {x b : Fin n → ℝ} {u v : Fin n → ℂ} {a μ : ℝ}
    {f : Tab.Data.Files} {B : Block b}

structure Setup (x b : Fin n → ℝ) (a μ : ℝ) : Prop where
  crossing : Crossing a μ
  count : 2 ≤ n
  mono : StrictMono x
  nearest : Nearest x b
  bound : ∀ u : Fin n → ℂ, |H x u| + outside b u / 10^8 ≤ μ * W b u
  shape : ∀ u : Fin n → ℂ, Profile.distance x b u a ≤ 10^18 * defect x b u μ

lemma outside_nn (h : ∀ i, 0 < b i) (u : Fin n → ℂ) : 0 ≤ outside b u := by
  apply sum_nonneg
  intro i _
  split_ifs
  · exact le_rfl
  exact size_nonneg h u i

theorem setup (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (hc : Crossing a μ) (hn : 2 ≤ n) (hx : StrictMono x) (hb : Nearest x b) :
    Setup x b a μ := by
  have hn' : 1 ≤ n := by omega
  refine ⟨hc,hn,hx,hb,?_,?_⟩
  · intro u
    have h := nearby_of_checks hr ht hc.test hn' hx hb u
    rw [hc.left,hc.right,← mul_add] at h
    have hl : (1:ℝ)/10^8 ≤ μ - tabLevel := by
      unfold tabLevel
      linarith only [hc.decimal.1]
    rw [split_weight hb.pos u]
    linarith only [h,mul_le_mul_of_nonneg_right hl (outside_nn hb.pos u)]
  · intro u
    exact (stability hr ht hc hn' hx hb u).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (le_abs_self _) _) (by norm_num))

namespace Setup
variable (h : Setup x b a μ)
include h

lemma abs_bound (u : Fin n → ℂ) : |H x u| ≤ μ * W b u :=
  (le_add_of_nonneg_right (div_nonneg (outside_nn h.nearest.pos u)
    (by norm_num : (0:ℝ) ≤ 10^8))).trans (h.bound u)

lemma defect_nn (u : Fin n → ℂ) : 0 ≤ defect x b u μ :=
  sub_nonneg.mpr ((le_abs_self _).trans (h.abs_bound u))

lemma defect_upper (u : Fin n → ℂ) : defect x b u μ ≤ 8 * W b u := by
  have ht : μ < 4 := by linarith only [h.crossing.decimal.2]
  unfold defect
  linarith only [(abs_le.mp (h.abs_bound u)).1,
    mul_le_mul_of_nonneg_right ht.le (W_nonneg h.nearest.toAdmissible u)]

lemma outside_le (u : Fin n → ℂ) : outside b u ≤ 10^8 * defect x b u μ := by
  unfold defect
  linarith only [h.bound u,le_abs_self (H x u)]

end Setup

def shapeB (x : Fin n → ℝ) (u : Fin n → ℂ) (a : ℝ) (B : Block b) : ℝ :=
  ∑ i, B.contribution x u a i

def keep (x : Fin n → ℝ) (u : Fin n → ℂ) (B : Block b) : Prop :=
  errB x B ≤ 1/10^6 ∧ 0 < weightB u B ∧ ∀ i, weightB u B ≤ 1000 * B.weights u i

def retained (x b : Fin n → ℝ) (u : Fin n → ℂ) : Finset (Block b) :=
  univ.filter (keep x u)

lemma mem_iff : B ∈ retained x b u ↔ keep x u B := by simp only [retained,mem_filter,mem_univ,true_and]

namespace Setup
variable (h : Setup x b a μ)
include h

lemma point_nn (u : Fin n → ℂ) (i : Fin B.len) : 0 ≤ B.weights u i :=
  size_nonneg h.nearest.pos u _

lemma weight_nn (u : Fin n → ℂ) (B : Block b) : 0 ≤ weightB u B :=
  sum_nonneg fun _ _ => h.point_nn _ _

lemma shape_nn (u : Fin n → ℂ) (B : Block b) : 0 ≤ shapeB x u a B :=
  sum_nonneg fun _ _ => B.contribution_nonneg h.mono h.nearest.toAdmissible u a _

lemma dev_le (u : Fin n → ℂ) (i : Fin B.len) :
    deviation (B.weights u) (B.model a) i ≤ shapeB x u a B := by
  have ht := single_le_sum (f := B.contribution x u a)
    (fun j _ => B.contribution_nonneg h.mono h.nearest.toAdmissible u a j) (mem_univ i)
  exact (le_add_of_nonneg_right (mul_nonneg
    (B.distortion_bounds h.mono h.nearest.toAdmissible i).1 (h.weight_nn u B))).trans ht

lemma ratio_le (u : Fin n → ℂ) (i : Fin B.len) :
    (ratio (B.weights u) (B.model a) i - rms (B.weights u) (B.model a))^2 ≤ shapeB x u a B := by
  have hm := B.model_range h.crossing.test
  have hd := h.dev_le (B := B) u i
  rw [deviation_eq (h.point_nn u) hm] at hd
  exact (le_mul_of_one_le_left (sq_nonneg _) (show 1 ≤ B.model a i by
    linarith only [(hm i).1])).trans hd

omit h in
lemma distortion_le (u : Fin n → ℂ) (B : Block b) :
    errB x B * weightB u B ≤ shapeB x u a B := by
  rw [errB,sum_mul]
  exact sum_le_sum fun _ _ => le_add_of_nonneg_left (sq_nonneg _)

theorem discarded {u : Fin n → ℂ} (he : B ∉ retained x b u) :
    weightB u B ≤ 10^6 * shapeB x u a B := by
  have hs := h.shape_nn u B
  have hw := h.weight_nn u B
  by_cases hd : errB x B ≤ 1/10^6
  · by_cases hp : 0 < weightB u B
    · have hbad : ¬∀ i, weightB u B ≤ 1000 * B.weights u i :=
        fun hy => he (mem_iff.mpr ⟨hd,hp,hy⟩)
      obtain ⟨i,hi⟩ := not_forall.mp hbad
      have hi' := lt_of_not_ge hi
      have hn : B.len ≤ 43 := by have := B.active; omega
      have hr := h.ratio_le (B := B) u i
      have hw' := weight_bound (h.point_nn u) (B.model_range h.crossing.test) hn
        (E := shapeB x u a B) i (by linarith only [hr,hs])
      change weightB u B ≤ _ at hw'
      linarith only [hs,hi',hw']
    linarith only [hs,hp]
  have ht := mul_le_mul_of_nonneg_right (lt_of_not_ge hd).le hw
  linarith only [ht,distortion_le (a := a) (x := x) u B]

end Setup
end WeightedHilbert.Bearing.Polar
