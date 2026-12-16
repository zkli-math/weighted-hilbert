import WeightedHilbert.CircleSum

/-!
# Cutting the circle and projecting to the real line
-/
noncomputable section
open Finset Real ComplexConjugate
open scoped Classical
namespace WeightedHilbert.Sieve.Lift
open Dirichlet
variable {ι : Type} [Fintype ι] {x b : ι → ℝ} {m n : ℕ} {a τ A : ℝ}

def project (t : ℝ) := (-Complex.I * (1+unit t) / (1-unit t)).re

def vector (x : ι → ℝ) (u : ι → ℂ) (i : ι) := 2*u i / (1-unit (x i))

lemma project_eq {t : ℝ} (ht : unit t ≠ 1) :
    (project t : ℂ) = -Complex.I * (1+unit t) / (1-unit t) := by
  apply Complex.conj_eq_iff_re.mp
  rw [map_div₀,map_mul,map_neg,Complex.conj_I,neg_neg,map_add,map_sub,map_one,
    unit_conj,← one_div (unit t),one_sub_div (unit_ne t),← neg_sub (1:ℂ) _]
  field_simp [unit_ne t,sub_ne_zero.mpr ht.symm]
  ring

lemma project_sub {s t : ℝ} (hs : unit s ≠ 1) (ht : unit t ≠ 1) :
    ((project s-project t:ℝ) : ℂ) =
    -2*Complex.I*(unit s-unit t)/((1-unit s)*(1-unit t)) := by
  rw [Complex.ofReal_sub,project_eq hs,project_eq ht]
  field_simp [sub_ne_zero.mpr hs.symm,sub_ne_zero.mpr ht.symm]
  ring

lemma project_dist {s t : ℝ} (hs : unit s ≠ 1) (ht : unit t ≠ 1) :
    |project s-project t| =
    2*‖unit s-unit t‖/(‖1-unit s‖*‖1-unit t‖) := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,project_sub hs ht,norm_div,norm_mul,
    norm_mul,norm_neg,norm_mul,Complex.norm_I,mul_one]
  norm_num

omit [Fintype ι] in
lemma project_pair (hb : Circular x b) (hc : ∀ i, unit (x i) ≠ 1)
    (u : ι → ℂ) (i j : ι) :
    Complex.I * conj (vector x u i) * vector x u j /
      ((project (x i) - project (x j) : ℝ) : ℂ) =
      2 * (conj (u i)*u j / (1-ratio (x i) (x j))) := by
  by_cases hij : i = j
  · subst j; simp
  have hp := ratio_ne hb hij
  rw [ratio_unit,Ne,div_eq_one_iff_eq (unit_ne _)] at hp
  rw [project_sub (hc i) (hc j),vector,vector,map_div₀,map_mul,map_ofNat,map_sub,
    map_one,unit_conj,← one_div (unit (x i)),one_sub_div (unit_ne _),
    ← neg_sub (1:ℂ) _,ratio_unit,one_sub_div (unit_ne _)]
  field_simp [unit_ne,sub_ne_zero.mpr (hc i).symm,sub_ne_zero.mpr (hc j).symm,
    sub_ne_zero.mpr (Ne.symm hp)]

lemma project_H (hb : Circular x b) (hc : ∀ i, unit (x i) ≠ 1)
    (u : ι → ℂ) :
    H (project ∘ x) (vector x u) = 2*remainder x u := by
  unfold H cForm remainder
  simp only [Function.comp_apply,project_pair hb hc,← mul_sum]
  simp [Complex.mul_re]

end WeightedHilbert.Sieve.Lift
