import WeightedHilbert.CompressionReflection

/-!
# Moving all sites on one side of a gap

We split the entropy into the two internal entropies and the interaction.
The internal terms are integrable by the phase identity. Their integrals
are unchanged when the second group moves by translation.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Compression

variable {ι : Type} [Fintype ι] {x m : ι → ℝ}

private theorem no_poles (x : ι → ℝ) : ∀ᵐ y : ℝ, ∀ i, y ≠ x i := by
  rw [ae_all_iff]
  intro i
  apply ae_iff.mpr
  simp

private theorem density_measurable (x m : ι → ℝ) : Measurable (density x m) := by
  unfold density pole
  fun_prop

private theorem compare_density (hm : ∀ i, 0 ≤ m i) {y z : ℝ}
    (hs : ∀ i, m i ≠ 0 → y ≠ x i ∧ (y-x i)^2 ≤ (z-x i)^2) :
    density x m z ≤ density x m y := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : m i = 0
  · simp [pole, hi]
  obtain ⟨hne,h⟩ := hs i hi
  exact div_le_div_of_nonneg_left (hm i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) h

private theorem density_left {p h : ℝ} (hh : 0 ≤ h) (hm : ∀ i, 0 ≤ m i)
    (hs : ∀ i, m i ≠ 0 → x i < p-h) :
    ∀ᵐ y : ℝ, y ≤ 2*p-h-y → density x m (2*p-h-y) ≤ density x m y := by
  filter_upwards [no_poles x] with y hy
  intro hle
  apply compare_density hm
  intro i hi
  refine ⟨hy i, ?_⟩
  have ha : 0 ≤ 2*p-h-2*x i := by linarith only [hs i hi, hh]
  nlinarith only [mul_nonneg ha (sub_nonneg.mpr hle)]

private theorem density_left_shift {p h : ℝ} (hh : 0 ≤ h) (hm : ∀ i, 0 ≤ m i)
    (hs : ∀ i, m i ≠ 0 → x i < p-h) (y : ℝ) (hy : p ≤ y+h) :
    density x m (y+h) ≤ density x m y := by
  apply compare_density hm
  intro i hi
  have ha : x i < y := by linarith only [hs i hi,hy]
  refine ⟨ha.ne', ?_⟩
  exact pow_le_pow_left₀ (sub_nonneg.mpr ha.le) (by linarith only [hh]) 2

private theorem density_right {p : ℝ} (hm : ∀ i, 0 ≤ m i)
    (hs : ∀ i, m i ≠ 0 → p < x i) :
    MonotoneOn (density x m) (Iic p) := by
  intro z _ y hy hzy
  apply compare_density hm
  intro i hi
  have ha : y < x i := lt_of_le_of_lt hy (hs i hi)
  refine ⟨ha.ne, ?_⟩
  have hb : 0 ≤ 2*x i-y-z := by linarith only [ha,hzy]
  nlinarith only [mul_nonneg hb (sub_nonneg.mpr hzy)]

private theorem density_right_reflect {p : ℝ} (hm : ∀ i, 0 ≤ m i)
    (hs : ∀ i, m i ≠ 0 → p < x i) :
    ∀ᵐ y : ℝ, p ≤ y → density x m (2*p-y) ≤ density x m y := by
  filter_upwards [no_poles x] with y hy
  intro hle
  apply compare_density hm
  intro i hi
  refine ⟨hy i, ?_⟩
  nlinarith only [mul_nonneg (sub_nonneg.mpr (hs i hi).le) (sub_nonneg.mpr hle)]

variable (R : ι → Prop) [DecidablePred R]

/-- Translate the sites selected by `R` by `-h`. -/
def move (x : ι → ℝ) (h : ℝ) (i : ι) : ℝ := if R i then x i-h else x i

private def leftMass (m : ι → ℝ) (i : ι) : ℝ := if R i then 0 else m i

private def rightMass (m : ι → ℝ) (i : ι) : ℝ := if R i then m i else 0

private theorem split_move (x m : ι → ℝ) (h y : ℝ) :
    entropy (move R x h) m 0 y =
      entropy x (leftMass R m) 0 y + entropy x (rightMass R m) 0 (y+h) +
      interaction (density x (leftMass R m) y) (density x (rightMass R m) (y+h)) := by
  have e : density (move R x h) m y =
      density x (leftMass R m) y + density x (rightMass R m) (y+h) := by
    unfold density
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : R i <;> simp [pole, move, leftMass, rightMass, hi,
      show y-(x i-h) = y+h-x i by ring]
  have f : (∑ i, phi (pole (move R x h) m i y)) =
      (∑ i, phi (pole x (leftMass R m) i y)) +
      (∑ i, phi (pole x (rightMass R m) i (y+h))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : R i <;> simp [pole, move, leftMass, rightMass, hi, phi,
      show y-(x i-h) = y+h-x i by ring]
  simp only [entropy, zero_add, show phi 0 = 0 by simp [phi], e, f, interaction]
  ring

private theorem split_old (x m : ι → ℝ) (y : ℝ) :
    entropy x m 0 y =
      entropy x (leftMass R m) 0 y + entropy x (rightMass R m) 0 y +
      interaction (density x (leftMass R m) y) (density x (rightMass R m) y) := by
  have e : move R x 0 = x := by funext i; simp [move]
  simpa only [e,add_zero] using split_move R x m 0 y

/-- Moving the right group left by `h` increases the entropy integral.
The gap condition is expressed by a separating point `p` for which all
left sites lie below `p-h` and all right sites above `p`. -/
theorem energy_le_move (hid : PhaseIdentity) (hmax : PhaseMaximum)
    {p h : ℝ} (hh : 0 ≤ h) (hm : ∀ i, 0 ≤ m i)
    (hx : Function.Injective x) (hy : Function.Injective (move R x h))
    (hl : ∀ i, ¬ R i → x i < p-h) (hr : ∀ i, R i → p < x i) :
    energy x m 0 ≤ energy (move R x h) m 0 := by
  have la : ∀ i, 0 ≤ leftMass R m i := by
    intro i
    unfold leftMass
    split
    exacts [le_rfl,hm i]
  have lb : ∀ i, 0 ≤ rightMass R m i := by
    intro i
    unfold rightMass
    split
    exacts [hm i,le_rfl]
  have sa : ∀ i, leftMass R m i ≠ 0 → x i < p-h := by
    intro i hi
    exact hl i (fun hR => hi (if_pos hR))
  have sb : ∀ i, rightMass R m i ≠ 0 → p < x i := by
    intro i hi
    apply hr i
    by_contra hR
    exact hi (if_neg hR)
  have ia := entropy_integrable hid hmax hx la (le_refl 0)
  have ib := entropy_integrable hid hmax hx lb (le_refl 0)
  have ic := entropy_integrable hid hmax hx hm (le_refl 0)
  have id' := entropy_integrable hid hmax hy hm (le_refl 0)
  let A := density x (leftMass R m)
  let B := density x (rightMass R m)
  have i₁ : Integrable (fun y => interaction (A y) (B y)) := by
    refine (ic.sub (ia.add ib)).congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply,Pi.add_apply,split_old R x m y,add_sub_cancel_left,A,B]
  have i₂ : Integrable (fun y => interaction (A y) (B (y+h))) := by
    refine (id'.sub (ia.add (ib.comp_add_right h))).congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply,Pi.add_apply,split_move R x m h y,add_sub_cancel_left,A,B]
  have hle := integral_interaction_le hh (density_nonneg x la) (density_nonneg x lb)
    (density_measurable x _) (density_measurable x _) (density_left hh la sa)
    (density_left_shift hh la sa) (density_right lb sb) (density_right_reflect lb sb) i₁ i₂
  unfold energy
  apply div_le_div_of_nonneg_right _ (by positivity)
  conv_lhs => arg 2; ext y; rw [split_old R x m y]
  conv_rhs => arg 2; ext y; rw [split_move R x m h y]
  rw [integral_add (ia.add'' ib) i₁, integral_add (ia.add'' (ib.comp_add_right h)) i₂,
    integral_add ia ib, integral_add ia (ib.comp_add_right h), integral_add_right_eq_self]
  exact add_le_add_left hle _

end WeightedHilbert.Compression
