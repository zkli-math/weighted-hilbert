import WeightedHilbert.RateProductInsert

/-!
# Product and residue identities

The simple fraction test has a correction precisely at a newly inserted
pole. This correction gives the constant term there without taking a limit.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators
namespace WeightedHilbert.Rate.Partial

open Finset
variable {ι κ : Type} [DecidableEq ι] [Fintype κ]
variable {x w : ι → κ → ℂ} {s : Finset ι} {A B : ι} {z : ℂ}

def Apart (x : ι → κ → ℂ) : Prop :=
  ∀ A B : ι, A ≠ B → ∀ j l, x A j ≠ x B l

def Avoids (x : ι → κ → ℂ) (s : Finset ι) (z : ℂ) : Prop :=
  ∀ A ∈ s, ∀ j, z ≠ x A j

omit [DecidableEq ι] [Fintype κ] in
lemma Apart.avoids (hx : Apart x) (h : B ∉ s) (j : κ) : Avoids x s (x B j) :=
  fun A ha l => hx B A (fun he => h (he.symm ▸ ha)) j l

omit [DecidableEq ι] [Fintype κ] in
lemma Avoids.mono {s' : Finset ι} (hz : Avoids x s z) (h : s' ⊆ s) : Avoids x s' z :=
  fun A ha => hz A (h ha)

lemma first_diff {u y : ℂ} (hzu : z ≠ u) (huy : u ≠ y) :
    diff (first z) y u = first z y * first z u - if z = y then sq z u else 0 := by
  rw [diff, first, first]
  by_cases h : z = y
  · subst y
    simp only [if_true,sq,sub_self,div_zero,sub_zero,zero_mul,zero_sub]
    rw [show u-z = -(z-u) by ring]
    field_simp [sub_ne_zero.mpr hzu]
  rw [if_neg h, sub_zero]
  field_simp [sub_ne_zero.mpr h, sub_ne_zero.mpr hzu, sub_ne_zero.mpr huy]
  ring

lemma first_moment (hz : Avoids x s z) {y : ℂ} (hy : Avoids x s y) :
    moment x w s (diff (first z) y) = first z y * moment x w s (first z) -
      if z = y then moment x w s (sq z) else 0 := by
  by_cases he : z = y
  · rw [if_pos he]
    simp only [moment,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun A ha => sum_congr rfl fun j _ => ?_
    rw [first_diff (hz A ha j) (hy A ha j).symm,if_pos he]
    ring
  rw [if_neg he,sub_zero]
  simp only [moment,mul_sum]
  refine sum_congr rfl fun A ha => sum_congr rfl fun j _ => ?_
  rw [first_diff (hz A ha j) (hy A ha j).symm,if_neg he]
  ring

private lemma insert_algebra (u v p d : ℂ) :
    1 + Complex.I * (u + v + Complex.I * (v*u - p*d)) =
      (1+Complex.I * v) * (1 + Complex.I * u) + p*d := by
  rw [mul_add Complex.I, ← mul_assoc Complex.I Complex.I, Complex.I_mul_I,
    mul_add (1+Complex.I*v), add_mul (1:ℂ) (Complex.I*v) (Complex.I*u),
    mul_mul_mul_comm Complex.I v Complex.I u, Complex.I_mul_I]
  ring

/-- Evaluation at a general point, possibly a pole of the newly inserted block. -/
lemma insert_first (hx : Apart x) (h : B ∉ s) (hz : Avoids x s z)
    (hr : ∀ j, Represents x w s (x B j)) :
    1 + Complex.I * moment x w (insert B s) (first z) =
      wave x w B z * (1 + Complex.I * moment x w s (first z)) +
      (∑ j, if z = x B j then w B j else 0) * moment x w s (sq z) := by
  have hm : (∑ j, w B j * moment x w s (diff (first z) (x B j))) =
      (∑ j, w B j * first z (x B j)) * moment x w s (first z) -
      (∑ j, if z = x B j then w B j else 0) * moment x w s (sq z) := by
    rw [sum_mul, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [first_moment hz (hx.avoids h j)]
    split_ifs <;> ring
  rw [insert_moment h hr, hm, insert_algebra]
  simp only [wave, first, mul_one_div]

lemma represents (hx : Apart x) (hz : Avoids x s z) : Represents x w s z := by
  induction s using Finset.induction_on generalizing z with
  | empty => simp [Represents,moment]
  | @insert B s h ih =>
    have hs := hz.mono (subset_insert _ _)
    have hr (j : κ) := ih (hx.avoids h j)
    have ht : (∑ j, if z = x B j then w B j else 0) = 0 :=
      sum_eq_zero fun j _ => if_neg (hz B (mem_insert_self _ _) j)
    rw [Represents, insert_first hx h hs hr, ht, zero_mul, add_zero, prod_insert h, ih hs]

lemma sum_coeff (x w : ι → κ → ℂ) (hx : Apart x) (s : Finset ι) :
    (∑ A ∈ s, ∑ j, coeff x w s A j) = ∑ A ∈ s, ∑ j, w A j := by
  have h : moment x w s (fun _ => 1) = ∑ A ∈ s, ∑ j, w A j := by
    induction s using Finset.induction_on with
    | empty => simp [moment]
    | @insert B s h ih =>
      have hr (j : κ) : Represents x w s (x B j) := represents hx (hx.avoids h j)
      have hd (j : κ) : moment x w s (diff (fun _ => 1) (x B j)) = 0 := by
        simp [moment,diff]
      rw [insert_moment h hr, ih, sum_insert h]
      simp [hd, add_comm]
  simpa only [moment,mul_one] using h

end WeightedHilbert.Rate.Partial
