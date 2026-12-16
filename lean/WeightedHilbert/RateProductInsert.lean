import WeightedHilbert.RateProductData

/-!
# Insertion of one rational factor

The divided difference formula treats the sum of residues, the rational
function itself and its derivative by three choices of test function.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators
namespace WeightedHilbert.Rate.Partial

open Finset
variable {ι κ : Type} [DecidableEq ι] [Fintype κ]
variable {x w : ι → κ → ℂ} {s : Finset ι} {A B : ι} {z : ℂ}

def wave (x w : ι → κ → ℂ) (B : ι) (z : ℂ) : ℂ :=
  1 + Complex.I * ∑ j, w B j / (z-x B j)

def coeff (x w : ι → κ → ℂ) (s : Finset ι) (B : ι) (j : κ) : ℂ :=
  w B j * ∏ A ∈ s.erase B, wave x w A (x B j)

def moment (x w : ι → κ → ℂ) (s : Finset ι) (K : ℂ → ℂ) : ℂ :=
  ∑ B ∈ s, ∑ j, coeff x w s B j * K (x B j)

def first (z u : ℂ) : ℂ := 1 / (z-u)

def sq (z u : ℂ) : ℂ := 1 / (z-u)^2

def diff (K : ℂ → ℂ) (y u : ℂ) : ℂ := (K u-K y)/(u-y)

def Represents (x w : ι → κ → ℂ) (s : Finset ι) (z : ℂ) : Prop :=
  1 + Complex.I * moment x w s (first z) = ∏ A ∈ s, wave x w A z

lemma old_coeff (h : B ∉ s) (hA : A ∈ s) (j : κ) :
    coeff x w (insert B s) A j = coeff x w s A j * wave x w B (x A j) := by
  have hne : B ≠ A := fun he => h (he.symm ▸ hA)
  have he : B ∉ s.erase A := fun hb => h (mem_of_mem_erase hb)
  rw [coeff,erase_insert_of_ne hne,prod_insert he,coeff]
  ring

lemma old_block (h : B ∉ s) (hA : A ∈ s) (K : ℂ → ℂ) :
    (∑ j, coeff x w (insert B s) A j * K (x A j)) =
      (∑ j, coeff x w s A j * K (x A j)) +
        Complex.I * ∑ l, w B l * ∑ j, coeff x w s A j * (K (x A j) / (x A j - x B l)) := by
  simp only [mul_sum]
  rw [sum_comm (f := fun l j => Complex.I *
    (w B l * (coeff x w s A j * (K (x A j) / (x A j - x B l)))))]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [old_coeff h hA, wave, mul_add, add_mul, mul_one]
  congr 1
  simp only [mul_sum,sum_mul]
  exact sum_congr rfl fun l _ => by ring

lemma old_blocks (h : B ∉ s) (K : ℂ → ℂ) :
    (∑ A ∈ s, ∑ j, coeff x w (insert B s) A j * K (x A j)) =
      moment x w s K + Complex.I * ∑ l, w B l * moment x w s (fun u => K u/(u-x B l)) := by
  rw [sum_congr rfl (fun A hA => old_block (x := x) (w := w) h hA K), sum_add_distrib]
  unfold moment
  congr 1
  simp only [mul_sum]
  rw [sum_comm (s := s)]

lemma diff_moment (K : ℂ → ℂ) (y : ℂ) :
    moment x w s (diff K y) = moment x w s (fun u => K u/(u-y)) +
      moment x w s (first y) * K y := by
  simp only [moment, sum_mul, ← sum_add_distrib, diff, first]
  refine sum_congr rfl fun A _ => sum_congr rfl fun j _ => ?_
  rw [show y-x A j = -(x A j-y) by ring, div_neg]
  ring

lemma insert_moment (h : B ∉ s) (hr : ∀ j, Represents x w s (x B j)) (K : ℂ → ℂ) :
    moment x w (insert B s) K = moment x w s K + (∑ j, w B j * K (x B j)) +
      Complex.I * ∑ j, w B j * moment x w s (diff K (x B j)) := by
  have hb (j : κ) : coeff x w (insert B s) B j = w B j *
      (1 + Complex.I * moment x w s (first (x B j))) := by
    rw [coeff, erase_insert h, hr j]
  rw [moment, sum_insert h, old_blocks h]
  simp only [hb, diff_moment, mul_add, add_mul, mul_one, sum_add_distrib]
  have h₁ : (∑ j, w B j * (Complex.I * moment x w s (first (x B j))) * K (x B j)) =
      Complex.I * ∑ j, w B j * (moment x w s (first (x B j)) * K (x B j)) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [h₁]
  ring

end WeightedHilbert.Rate.Partial
