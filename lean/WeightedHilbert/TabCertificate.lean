import WeightedHilbert.TabLayoutLists
import WeightedHilbert.TabPolynomialSound

/-!
# The table certificate of Sections 7 and 9

The proof takes an arbitrary finite layout with raw integer step data.
It requires the two executable verifications and the estimates on the
step integrals. The charge at one can be supplied separately from the
grid of passing comparisons.
-/
noncomputable section
namespace WeightedHilbert.Tab
open Strings

/-- The raw list and price checks, given the pointwise comparisons. -/
theorem d12_sound (d : Layout) (mesh : List ℕ) (K L : ℕ → List ℕ) (J₁ : D4Values)
    (hs : d.StepData mesh K L) (ho : d.AtOne mesh K J₁)
    (hp : D4Points d.toD4Input (d.row mesh K L) (fun i => d.rev[i]!))
    (hc : d12Check d J₁ = true)
    {κ c : ℝ} (hκ : 1 ≤ κ) (hbudget : κ*T₀ ≤ Real.pi*c) :
    TableCertificate (scaleEnds κ (liftEnds d.ends)) c := by
  obtain ⟨hd,hlist⟩ := Bool.and_eq_true_iff.mp hc
  have h : d.Checked mesh K L J₁ := ⟨Layout.coherent hd,hs,ho,hp⟩
  exact h.table hlist hκ hbudget

/-- The scalar comparisons are all supplied by the integer tests on
the grid. It remains to verify the actual integral bounds and the two
Boolean equalities for the chosen data. -/
theorem table_of_checks (d : Layout) (mesh : List ℕ) (K L : ℕ → List ℕ)
    (J₁ : D4Values) (Y : List ℚ) (J : ℚ → D4Values)
    (hs : d.StepData mesh K L) (ho : d.AtOne mesh K J₁) (hp : d.Chords mesh K L Y J)
    (h12 : d12Check d J₁ = true) (h4 : d4Check d.toD4Input Y J = true)
    {κ c : ℝ} (hκ : 1 ≤ κ) (hbudget : κ*T₀ ≤ Real.pi*c) :
    TableCertificate (scaleEnds κ (liftEnds d.ends)) c := by
  have h := d4_sound _ _ _ _ _ (Layout.bridge_of_d12 h12 hp) h4
  exact d12_sound d mesh K L J₁ hs ho h h12 hκ hbudget

/-- The same checks supply the common end values with the required
normalization at the boundary carrying label zero. -/
theorem common_of_d12 {d : Layout} {J₁ : D4Values} (h12 : d12Check d J₁ = true)
    {D : ℝ} (hD : D₀ ≤ D) : Common (scaleEnds (D/D₀) (liftEnds d.ends)) D := by
  have hd := (Layout.coherent (Bool.and_eq_true_iff.mp h12).1).ends_valid
  have hκ := (one_le_div D₀_pos).mpr hD
  simpa only [div_mul_cancel₀ _ D₀_pos.ne'] using hd.common hκ

end WeightedHilbert.Tab
