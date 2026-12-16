import WeightedHilbert.RateProductFraction

/-!
# Logarithmic derivative and the constant at a pole

The test function 1/(z-u)² gives the product rule. At the distinguished
pole the corresponding logarithmic derivative multiplies the residue.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators
namespace WeightedHilbert.Rate.Partial

open Finset
variable {ι κ : Type} [DecidableEq ι] [Fintype κ]
variable {x w : ι → κ → ℂ} {s : Finset ι} {A B : ι} {z : ℂ}

def slope (x w : ι → κ → ℂ) (B : ι) (z : ℂ) : ℂ :=
  ∑ j, w B j / (z - x B j)^2

lemma sq_diff {u y : ℂ} (hzu : z ≠ u) (hzy : z ≠ y) (huy : u ≠ y) :
    diff (sq z) y u = first z y * sq z u + sq z y * first z u := by
  unfold diff first sq
  field_simp [sub_ne_zero.mpr hzy, sub_ne_zero.mpr hzu, sub_ne_zero.mpr huy]
  ring

lemma sq_moment (hz : Avoids x s z) {y : ℂ} (hy : Avoids x s y) (hzy : z ≠ y) :
    moment x w s (diff (sq z) y) = first z y * moment x w s (sq z) +
      sq z y * moment x w s (first z) := by
  simp only [moment,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun A ha => sum_congr rfl fun j _ => ?_
  rw [sq_diff (hz A ha j) hzy (hy A ha j).symm]
  ring

lemma insert_sq (hx : Apart x) (h : B ∉ s) (hz : Avoids x s z)
    (hz' : ∀ j, z ≠ x B j) (hr : ∀ j, Represents x w s (x B j)) :
    moment x w (insert B s) (sq z) =
      wave x w B z * moment x w s (sq z) +
      slope x w B z * (1 + Complex.I * moment x w s (first z)) := by
  have hm : (∑ j, w B j * moment x w s (diff (sq z) (x B j))) =
      (∑ j, w B j * first z (x B j)) * moment x w s (sq z) +
      (∑ j, w B j * sq z (x B j)) * moment x w s (first z) := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [sq_moment hz (hx.avoids h j) (hz' j)]
    ring
  rw [insert_moment h hr, hm]
  simp only [wave, slope, first, sq, mul_one_div]
  ring

lemma product_rule (hx : Apart x) (hz : Avoids x s z) (hf : ∀ A ∈ s, wave x w A z ≠ 0) :
    moment x w s (sq z) =
      (∏ A ∈ s, wave x w A z) * ∑ A ∈ s, slope x w A z / wave x w A z := by
  induction s using Finset.induction_on with
  | empty => simp [moment]
  | @insert B s h ih =>
    have hs := hz.mono (subset_insert _ _)
    have hr (j : κ) : Represents x w s (x B j) := represents hx (hx.avoids h j)
    have hb := hf B (mem_insert_self _ _)
    have ht := ih hs (fun A ha => hf A (mem_insert_of_mem ha))
    rw [insert_sq hx h hs (hz B (mem_insert_self _ _)) hr,
      ht, represents (w := w) hx hs, prod_insert h, sum_insert h]
    field_simp
    ring

/-- At the pole, field division in the partial fractions removes its singular term. -/
theorem constant_at (hx : Apart x) (hB : B ∈ s) (hj : Function.Injective (x B))
    (j : κ) (hf : ∀ A ∈ s.erase B, wave x w A (x B j) ≠ 0) :
    1 + Complex.I * moment x w s (first (x B j)) =
      (∏ A ∈ s.erase B, wave x w A (x B j)) * (wave x w B (x B j) +
        w B j * ∑ A ∈ s.erase B, slope x w A (x B j) / wave x w A (x B j)) := by
  have hh : B ∉ s.erase B := notMem_erase _ _
  have hz := hx.avoids hh j
  have hr (l : κ) : Represents x w (s.erase B) (x B l) := represents hx (hx.avoids hh l)
  have he : (∑ l, if x B j = x B l then w B l else 0) = w B j := by
    rw [sum_eq_single j]
    · exact if_pos rfl
    · intro l _ hl
      exact if_neg fun e => hl (hj e.symm)
    · exact fun h => (h (mem_univ _)).elim
  have hp := insert_first hx hh hz hr
  rw [insert_erase hB, he, product_rule hx hz hf, hr j] at hp
  exact hp.trans (by ring)

end WeightedHilbert.Rate.Partial
