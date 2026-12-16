import WeightedHilbert.CircleLimit
import WeightedHilbert.FiniteMaximum

/-!
# The sharp coefficient with exactly r frequencies
-/
noncomputable section
open Finset Real ComplexConjugate Filter
open scoped Classical Topology
namespace WeightedHilbert.Sieve.Fixed
open Dirichlet Rate
variable {r m N : ℕ} {A τ : ℝ} {x b : Fin r → ℝ}

lemma on_line (h : Periodic r A τ) (hr : 2 ≤ r) (ha : 0 < A) (ht : 0 ≤ τ)
    (hb : Admissible x b) (u : Fin r → ℂ) :
    ‖hilbertSum x u‖ ≤ (π*A) * W b u := by
  apply le_of_tendsto (shrink_limit hb u).norm
  filter_upwards [self_mem_nhdsWithin,circular_small hb] with t ht' hs
  change 0 < t at ht'
  have hh := (h.dual hr ha).boundary.absolute hs (rotate (fun i => t*x i) u π)
  have he : rotate (fun i => t*x i) (rotate (fun i => t*x i) u π) (-π) = u := by
    rw [rotate_rotate,add_neg_cancel]; funext i; simp [rotate]
  rw [← circle_norm,he,total_rotate,weight_rotate,scaled_weight] at hh
  have hv := (le_add_of_nonneg_right (mul_nonneg ht (total_nonneg u))).trans hh
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos pi_pos ht')]
  exact (mul_le_mul_of_nonneg_left hv (mul_pos pi_pos ht').le).trans_eq (by field_simp)

lemma lower (hr : 2 ≤ r) (ha : 0 < A) (ht : 0 ≤ τ) (h : Periodic r A τ) :
    finiteConstant r / π ≤ A := by
  obtain ⟨x,b,u,_,hb,hu,he⟩ := (FixedSize.maximum hr).1
  rw [div_le_iff₀ pi_pos,mul_comm,← he,div_le_iff₀ (W_pos hb.toAdmissible hu)]
  exact on_line h hr ha ht hb.toAdmissible u

def best (r : ℕ) (τ : ℝ) := sInf {A : ℝ | 0 < A ∧ Periodic r A τ}

lemma lower_pos (hr : 2 ≤ r) : 0 < finiteConstant r / π :=
  div_pos (lt_of_le_of_lt (FixedSize.nonneg (show 1 ≤ r-1 by omega))
    (FixedSize.prev_strict hr)) pi_pos

lemma best_bounds (hr : 2 ≤ r) (ht : τ ∈ Set.Icc (0:ℝ) 1) :
    finiteConstant r / π ≤ best r τ ∧ ∀ m : ℕ, 0 < m → best r τ ≤ comparison r m := by
  have hu (n : ℕ) (hn : 0 < n) : 0 < comparison r n ∧ Periodic r (comparison r n) τ :=
    ⟨comparison_pos hr hn,(upper hr hn ht.2).periodic⟩
  have hl : ∀ A ∈ {A : ℝ | 0 < A ∧ Periodic r A τ}, finiteConstant r / π ≤ A :=
    fun _ h => lower hr h.1 ht.1 h.2
  exact ⟨le_csInf ⟨_,hu 1 one_pos⟩ hl,fun n hn => csInf_le ⟨_,hl⟩ (hu n hn)⟩

lemma best_periodic (hr : 2 ≤ r) (ht : τ ∈ Set.Icc (0:ℝ) 1) :
    IsLeast {A : ℝ | 0 < A ∧ Periodic r A τ} (best r τ) := by
  refine ⟨⟨(lower_pos hr).trans_le (best_bounds hr ht).1,?_⟩,fun _ h =>
    csInf_le ⟨_, fun _ hz => lower hr hz.1 ht.1 hz.2⟩ h⟩
  intro x b hb u
  by_cases he : u = 0
  · simp [he,circleSum,total,W,weight,mass]
  have hw := W_pos hb.toCircular.admissible he
  rw [← div_le_iff₀ hw,best]
  refine le_csInf ⟨comparison r 1,comparison_pos hr one_pos,(upper hr one_pos ht.2).periodic⟩ ?_
  intro A ha
  exact (div_le_iff₀ hw).mpr (ha.2 x b hb u)

lemma best_primal (hr : 2 ≤ r) (ht : τ ∈ Set.Icc (0:ℝ) 1) :
    IsLeast {A : ℝ | 0 < A ∧ Primal r A τ} (best r τ) := by
  have he : {A : ℝ | 0 < A ∧ Primal r A τ} = {A : ℝ | 0 < A ∧ Periodic r A τ} := by
    ext A
    exact and_congr_right (fun ha => primal_iff hr ha ht.2)
  rw [he]
  exact best_periodic hr ht

end WeightedHilbert.Sieve.Fixed
