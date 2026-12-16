import WeightedHilbert.StoppingCosts
import WeightedHilbert.StoppingProbability

/-! # Exact decomposition of a site integral into the two spatial sums -/
noncomputable section
open MeasureTheory
namespace WeightedHilbert.Stopping

variable {n : ℕ}

def siteCharge (x b : Fin n → ℝ) (r l : Fin n → Ray) (p q : Fin n → ℝ)
    (j : Fin n) (y : ℝ) : ℝ :=
  charge Finset.univ (fun i => |y - x i|)
    (fun i => exponent (r i) (l i) (p i) (q i) (x i) (b i) y) j

def rightSum (x b : Fin n → ℝ) (r l : Fin n → Ray) (p q : Fin n → ℝ)
    (j : Fin n) : ℝ :=
  ∑ i, if j < i then
    passing (r i) (l i) (b i / (x i - x j)) (p i) (q i) / (x i - x j) else 0

variable {x b p q : Fin n → ℝ} {r l : Fin n → Ray}

theorem site_subprobability (hx : StrictMono x) (hb : ∀ i, 0 < b i)
    (hr : ∀ i, Good (r i) (p i)) (hl : ∀ i, Good (l i) (q i)) :
    ∀ᵐ y : ℝ, (∑ i, Real.exp (-siteCharge x b r l p q i y)) ≤ 1 :=
  stopping_subprobability hx.injective
    (fun i y => exponent (r i) (l i) (p i) (q i) (x i) (b i) y)
    (fun i _ h => exponent_pos (hr i) (hl i) (hb i) h)

lemma left_sum_eq (x b : Fin n → ℝ) (r l : Fin n → Ray) (p q : Fin n → ℝ)
    (j : Fin n) :
    (∑ i, if i < j then
      passing (l i) (r i) (b i / (x j - x i)) (q i) (p i) / (x j - x i) else 0) =
    rightSum (fun i => -x i.rev) (fun i => b i.rev) (fun i => l i.rev) (fun i => r i.rev)
      (fun i => q i.rev) (fun i => p i.rev) j.rev := by
  unfold rightSum
  apply Fintype.sum_equiv Fin.revPerm
  intro i
  have hv : Fin.revPerm i = i.rev := rfl
  simp only [hv, Fin.rev_lt_rev, Fin.rev_rev, neg_sub_neg]

lemma pass_integral (hx : StrictMono x) (hb : ∀ i, 0 < b i)
    (hr : ∀ i, Good (r i) (p i)) (hl : ∀ i, Good (l i) (q i)) (j i : Fin n) :
    Integrable (passCost (r i) (l i) (p i) (q i) (x i) (b i) (x j)) ∧
    (∫ y, passCost (r i) (l i) (p i) (q i) (x i) (b i) (x j) y) =
      (if j < i then
        passing (r i) (l i) (b i / (x i - x j)) (p i) (q i) / (x i - x j) else 0) +
      (if i < j then
        passing (l i) (r i) (b i / (x j - x i)) (q i) (p i) / (x j - x i) else 0) := by
  rcases lt_trichotomy j i with h|h|h
  · rw [if_pos h, if_neg (not_lt.mpr h.le), add_zero]
    exact pass_integral_right (hr i) (hl i) (hx h) (hb i)
  · subst j
    have he : passCost (r i) (l i) (p i) (q i) (x i) (b i) (x i) = 0 := by
      funext y
      simp [passCost]
    simp [he]
    exact integrable_zero _ _ _
  · rw [if_neg (not_lt.mpr h.le), if_pos h, zero_add]
    exact pass_integral_left (hr i) (hl i) (hx h) (hb i)

/-- Exactly the stop cost plus both sums of passing costs. Reflection
interchanges the rays, ratios and indices in the second spatial sum. -/
theorem cost_integral (hx : StrictMono x) (hb : ∀ i, 0 < b i)
    (hr : ∀ i, Good (r i) (p i)) (hl : ∀ i, Good (l i) (q i)) (j : Fin n) :
    Integrable (fun y => siteCharge x b r l p q j y / (y - x j)^2) ∧
    (∫ y, siteCharge x b r l p q j y / (y - x j)^2) =
      (A (r j) (p j) + A (l j) (q j)) / b j + rightSum x b r l p q j +
      rightSum (fun i => -x i.rev) (fun i => b i.rev) (fun i => l i.rev) (fun i => r i.rev)
        (fun i => q i.rev) (fun i => p i.rev) j.rev := by
  let f := fun i => passCost (r i) (l i) (p i) (q i) (x i) (b i) (x j)
  let g := stopCost (r j) (l j) (p j) (q j) (x j) (b j)
  have hg := stop_integral (hr j) (hl j) (x j) (hb j)
  have hf (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (f i) :=
    (pass_integral hx hb hr hl j i).1
  have he : (fun y => siteCharge x b r l p q j y / (y - x j)^2) =
      fun y => g y + ∑ i, f i y := by
    funext y
    rw [siteCharge, charge, add_div, Finset.sum_div]
    rfl
  rw [he]
  have hsum := integrable_finset_sum Finset.univ hf
  refine ⟨hg.1.add hsum, ?_⟩
  rw [integral_add hg.1 hsum, integral_finset_sum Finset.univ hf, ← left_sum_eq,
    add_assoc, rightSum, ← Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) hg.2 (Finset.sum_congr rfl fun i _ =>
    (pass_integral hx hb hr hl j i).2)

end WeightedHilbert.Stopping
