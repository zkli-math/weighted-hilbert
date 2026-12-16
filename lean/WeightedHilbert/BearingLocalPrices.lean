import WeightedHilbert.BearingLocalPricesEstimate

/-!
# Prices on a permitted subset

Restrict the Hilbert form to the permitted sites and apply the arbitrary
width estimate with d i = c i * b i. The original weights are retained
throughout, including when some coefficients vanish.
-/
noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace WeightedHilbert.Bearing.Band.Local

namespace Pricing
variable {n : ℕ} {x b c : Fin n → ℝ} {u : Fin n → ℂ} {s : Finset (Fin n)}

lemma on_list_sum {M : Type} [AddCommMonoid M] (hu : OnList u s)
    (f : Fin n → M) (hf : ∀ i, u i = 0 → f i = 0) :
    (∑ i : s, f i) = ∑ i, f i := by
  rw [← sum_subtype s (fun _ => Iff.rfl) f]
  exact sum_subset (subset_univ _) (fun i _ hi => hf i (by_contra fun h => hi (hu i h)))

lemma restrict_H (x : Fin n → ℝ) (hu : OnList u s) :
    H (fun i : s => x i) (fun i => u i) = H x u := by
  let f (i j : Fin n) := Complex.I * (starRingEnd ℂ) (u i) * u j / ((x i-x j : ℝ) : ℂ)
  have h (i : s) : (∑ j : s, f i j) = ∑ j, f i j :=
    on_list_sum hu (f i) (by intro j hj; simp [f,hj])
  change (∑ i : s, ∑ j : s, f i j).re = (∑ i, ∑ j, f i j).re
  simp_rw [h]
  exact congrArg Complex.re (on_list_sum hu (fun i => ∑ j, f i j)
    (by intro i hi; simp [f,hi]))

lemma rescale (x : Fin n → ℝ) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (u : Fin n → ℂ) (i : s) :
    mass u i * budget (fun j : s => x j) (fun j => c j*b j) i ≤
      4 * (Profile.sizeOf b u i * (1/c i + ∑ j ∈ s, c j * Rate.kernel x b j i)) := by
  have he : (∑ j ∈ s, c j * Rate.kernel x b j i) =
      b i * (∑ j : s, c j*b j / |x j-x i|^2) := by
    rw [sum_subtype s (fun _ => Iff.rfl) (fun j => c j * Rate.kernel x b j i),mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold Rate.kernel
    ring
  rw [he,Profile.sizeOf,budget]
  have h := hb i
  have h' := hc i
  field_simp
  nlinarith only [mass_nonneg u i]

end Pricing

/-- The first-diagonal argument needs only the absolute constant four. -/
theorem prices : Prices := by
  refine ⟨4,by norm_num,?_⟩
  intro n x b hx hb s c hc u hu
  have he := Pricing.arbitrary_widths (x := fun i : s => x i) (d := fun i => c i*b i)
    (hx.injective.comp Subtype.val_injective) (fun i => mul_pos (hc i) (hb.pos i))
    (fun i => u i)
  rw [Pricing.restrict_H x hu] at he
  refine he.trans ?_
  unfold pay
  rw [mul_sum]
  refine (sum_le_sum (fun (i : s) _ => Pricing.rescale x hb.pos hc u i)).trans_eq ?_
  exact Pricing.on_list_sum hu
    (fun i => 4 * (Profile.sizeOf b u i * (1/c i + ∑ j ∈ s, c j * Rate.kernel x b j i)))
    (by intro i hi; simp [Profile.sizeOf,mass,hi])

end WeightedHilbert.Bearing.Band.Local
