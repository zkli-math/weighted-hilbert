import WeightedHilbert.CircleAverage

/-!
# Fixing the number of frequencies in the weighted large sieve
-/
noncomputable section
open Finset Real ComplexConjugate Filter
open scoped Classical Topology
namespace WeightedHilbert.Sieve.Fixed
open Dirichlet Rate
variable {r m N : ℕ} {A τ : ℝ} {x b : Fin r → ℝ}

def Primal (r : ℕ) (A τ : ℝ) : Prop :=
  ∀ x b : Fin r → ℝ, NearestMod x b →
    ∀ (N : ℕ), 0 < N → ∀ a : Fin N → ℂ,
      W (D A τ N b) (fourier x a) ≤ total a

def Periodic (r : ℕ) (A τ : ℝ) : Prop :=
  ∀ x b : Fin r → ℝ, NearestMod x b →
    ∀ u : Fin r → ℂ, ‖circleSum x u‖ + τ * total u ≤ A * W b u

def Dual (r : ℕ) (A τ : ℝ) : Prop :=
  ∀ x b : Fin r → ℝ, Circular x b →
    ∀ (u : Fin r → ℂ) (N : ℕ), 0 < N →
      sample x u N ≤ (N - τ)*total u + A * W b u

def Boundary (r : ℕ) (A τ : ℝ) : Prop :=
  ∀ x b : Fin r → ℝ, Circular x b →
    ∀ u : Fin r → ℂ, 2*remainder x u + τ * total u ≤ A * W b u

lemma Primal.dual (h : Primal r A τ) (hr : 2 ≤ r) (ha : 0 < A) (ht : τ ≤ 1) :
    Dual r A τ := by
  letI : Nontrivial (Fin r) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa)
  intro x b hb u N hn
  obtain ⟨d,hd,hle⟩ := nearest_exists hb
  have hh := (duality x (D_pos ha ht hn hd.toCircular) N).mp (h x d hd N hn) u
  rw [cost_D] at hh
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      div_le_div_of_nonneg_left (mass_nonneg u i) (hb.pos i) (hle i)) ha.le))

lemma Dual.primal (h : Dual r A τ) (ha : 0 < A) (ht : τ ≤ 1) :
    Primal r A τ := by
  intro x b hb N hn
  apply (duality x (D_pos ha ht hn hb.toCircular) N).mpr
  intro u
  rw [cost_D]
  exact h x b hb.toCircular u N hn

lemma Dual.boundary (h : Dual r A τ) : Boundary r A τ := by
  intro x b hb u
  have hT : Tendsto (fun n : ℕ => P*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop P_pos
  apply le_of_tendsto_of_tendsto
    ((((remainder_limit hb u).const_mul 2).add_const (τ * total u)).comp hT)
    (((W_limit hb.admissible u).const_mul A).comp hT)
  filter_upwards [hT.eventually (eventually_gt_atTop 0),
    hT.eventually (adjusted_circular hb u)] with n hn ha
  have hs := h _ _ ha u (n+1) (Nat.succ_pos n)
  have hw := reflected_error ha u n (terminal x u hn)
  dsimp only [Function.comp_apply]
  linarith only [hs,hw]

lemma Boundary.absolute (h : Boundary r A τ) (hb : Circular x b) (u : Fin r → ℂ) :
    |2*remainder x u| + τ*total u ≤ A*W b u := by
  have he := h x b hb (rotate x (fun i => conj (u i)) P)
  rw [opposite,total_rotate,weight_rotate,total,W,mass_conj] at he
  rw [← le_sub_iff_add_le,abs_le]
  exact ⟨by unfold W total;linarith only [he],le_sub_iff_add_le.mpr (h x b hb u)⟩

lemma Boundary.periodic (h : Boundary r A τ) : Periodic r A τ := by
  intro x b hb u
  have hs := h.absolute hb.toCircular (rotate x u π)
  have hz : rotate x (rotate x u π) (-π) = u := by
    rw [rotate_rotate,add_neg_cancel]
    funext i
    simp [rotate]
  rwa [← circle_norm,hz,total_rotate,weight_rotate] at hs

lemma Periodic.dual (h : Periodic r A τ) (hr : 2 ≤ r) (ha : 0 < A) : Dual r A τ := by
  letI : Nontrivial (Fin r) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa)
  intro x b hb u n _
  obtain ⟨d,hd,hle⟩ := nearest_exists hb
  have hh (v : Fin r → ℂ) : |2 * remainder x v| ≤ A * W b v - τ * total v := by
    have hw := h x d hd (rotate x v (-π))
    rw [circle_norm,total_rotate,weight_rotate] at hw
    exact le_sub_iff_add_le.mpr (hw.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        div_le_div_of_nonneg_left (mass_nonneg v i) (hb.pos i) (hle i)) ha.le))
  have h1 := (abs_le.mp (hh u)).2
  have h2 := (abs_le.mp (hh (rotate x u (P*n)))).1
  rw [weight_rotate,total_rotate] at h2
  linarith only [sample_error hb u n,h1,h2]

lemma primal_iff (hr : 2 ≤ r) (ha : 0 < A) (ht : τ ≤ 1) :
    Primal r A τ ↔ Periodic r A τ :=
  ⟨fun h => (h.dual hr ha ht).boundary.periodic,fun h => (h.dual hr ha).primal ha ht⟩

end WeightedHilbert.Sieve.Fixed
