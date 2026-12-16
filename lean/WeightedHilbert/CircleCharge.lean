import WeightedHilbert.CircleProject
import WeightedHilbert.FiniteSplit

/-!
# Bounding the cost of the cut pointwise
-/
noncomputable section
open Finset Real ComplexConjugate
open scoped Classical
namespace WeightedHilbert.Sieve.Lift
open Dirichlet
variable {ι : Type} [Fintype ι] {x b : ι → ℝ} {m n : ℕ} {a τ A : ℝ}

def charge (x b : ι → ℝ) (i : ι) := 1/(π*b i)+1+2/‖1-unit (x i)‖
def radius (x b : ι → ℝ) (i : ι) := (2/‖1-unit (x i)‖)^2 / charge x b i

omit [Fintype ι] in
lemma charge_pos (hb : Circular x b) (i : ι) : 0 < charge x b i := by
  have hi := hb.pos i
  unfold charge
  positivity

lemma chord_pos {s : ℝ} (hs : unit s ≠ 1) : 0 < ‖1-unit s‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr hs.symm)

omit [Fintype ι] in
lemma projection (hb : Circular x b) (hc : ∀ i, unit (x i) ≠ 1) :
    Admissible (project ∘ x) (radius x b) := by
  refine ⟨fun i => div_pos (pow_pos (div_pos (by norm_num) (chord_pos (hc i))) _) (charge_pos hb i),
    fun i j hij => ?_⟩
  have hi := chord_pos (hc i)
  have hj := chord_pos (hc j)
  have hv := chord_bound (hb.pos i) (hb.sep i j hij)
  rw [← chord_pair,norm_sub_rev] at hv
  have hp : 0 < ‖unit (x i) - unit (x j)‖ :=
    lt_of_lt_of_le (mul_pos (by norm_num) (hb.pos i)) hv.1
  have hw : 2*‖1-unit (x j)‖/(‖1-unit (x i)‖*‖unit (x i)-unit (x j)‖) ≤ charge x b i := by
    apply le_trans _ (add_le_add_right hv.2 (2/‖1-unit (x i)‖))
    field_simp
    have ht := dist_triangle (1:ℂ) (unit (x i)) (unit (x j))
    simp only [dist_eq_norm] at ht
    linarith only [ht]
  rw [Function.comp_apply,Function.comp_apply,project_dist (hc i) (hc j),radius]
  have he := charge_pos hb i
  field_simp at hw ⊢
  linarith only [hw]

lemma project_W (hb : Circular x b) (hc : ∀ i, unit (x i) ≠ 1) (u : ι → ℂ) :
    W (radius x b) (vector x u) = ∑ i, charge x b i * mass u i := by
  refine sum_congr rfl (fun i _ => ?_)
  have hp := charge_pos hb i
  have hi := chord_pos (hc i)
  rw [mass,mass,vector,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    norm_div,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,radius]
  field_simp

end WeightedHilbert.Sieve.Lift
