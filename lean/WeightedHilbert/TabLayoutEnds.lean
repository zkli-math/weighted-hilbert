import WeightedHilbert.TabLayoutPrices

/-!
# Checking the two ends of a list

The argument j is the inward ray. The four entrance comparisons are
indexed by the label of the receiving string.
-/
noncomputable section
namespace WeightedHilbert.Tab.Layout
open Strings

variable {d : Layout} {mesh : List ℕ} {K L : ℕ → List ℕ}
  {J : D4Values} {j : ℕ} {a : Label}

private theorem Checked.incoming (h : d.Checked mesh K L J) (hj : j < d.rows.size)
    (he : (d.row mesh K L d.rev[j]!).K = (d.row mesh K L d.rev[j]!).L)
    (hm : j ∈ d.groups.inward[a.val]!) (hc : d.capCheck a.val (d.firstCost J j) = true) :
    Incoming (knots d.X) d.ends a (d.target mesh K L j) := by
  have hz : ((3/16 : ℚ) : ℝ) = σ := by norm_num [σ]
  have hr : ((23/32 : ℚ) : ℝ) = ρ := by norm_num [ρ]
  have flat : ∀ y z, d.target mesh K L j y z = d.target mesh K L j y y := Row.target_flat he
  constructor
  · intro ha
    subst a
    have u := (h.points.in0 j hm hj).front (h.data.ends 1 (by decide)) (by norm_num)
    rw [hz] at u
    exact ⟨h.budget_zero hj hc,u⟩
  · intro ha
    subst a
    exact (h.points.in1 j hm hj).back h.data.ends_valid flat
  · intro ha
    subst a
    have u := (h.points.in2 j hm hj).front (h.data.ends 3 (by decide)) (by norm_num)
    rw [hr] at u
    exact ⟨h.budget_two hj hc,u⟩
  · intro ha
    subst a
    have u := (h.points.in3 j hm hj).back (fun _ => flat)
    rw [hz,hr,h.data.M2_real] at u
    exact u

theorem Checked.endpoint (h : d.Checked mesh K L J) (hj : j < d.rows.size)
    (hc : d.endCheck J a.val j = true) :
    EndRow d.ends a (d.row mesh K L d.rev[j]!) ∧
      Incoming (knots d.X) d.ends a (d.target mesh K L j) := by
  simp only [endCheck,Bool.and_eq_true,Array.contains_iff_mem,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨he,hm⟩,hl,hv,hr⟩,hcap⟩ := hc
  have hi := h.data.rev j hj
  have flat := h.steps.flat hi he
  refine ⟨⟨flat,?_,?_,?_⟩,h.incoming hj flat hm hcap⟩
  · change d.rows[d.rev[j]!]!.lifted = decide (a = 1)
    rw [hl]
    simp [Fin.ext_iff]
  · intro z _
    simp only [row,ends,hv]
  · rw [← h.data.reserve hi]
    change (d.M[a.val]! : ℝ)/10^13 ≤ _
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast hr

end WeightedHilbert.Tab.Layout
