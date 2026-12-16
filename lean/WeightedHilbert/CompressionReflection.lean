import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import WeightedHilbert.Foundation

/-!
# Comparing the interaction across one gap

A translation by `-h` is a reflection on the symmetric minorant of the
right-hand density. The difference between the two interactions is supported
on the right, where the left density increases under the same translation.
This supplies the integral comparison in Section 6.1 without a decomposition
into superlevel sets.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Compression

/-- The interaction of two nonnegative densities. -/
def interaction (a b : ℝ) : ℝ := phi (a + b) - phi a - phi b

private theorem mixed {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : 0 ≤ c) (hcd : c ≤ d) :
    interaction a d + interaction b c ≤ interaction a c + interaction b d := by
  have h := phi_increment_mono (add_nonneg ha hc) (add_le_add_right hab c) (sub_nonneg.mpr hcd)
  rw [show a+c+(d-c) = a+d by ring, show b+c+(d-c) = b+d by ring] at h
  unfold interaction
  linarith only [h]

/-- Reflect the part of the density lying to the left of `p`. -/
def mirror (p : ℝ) (B : ℝ → ℝ) (y : ℝ) : ℝ := B (min y (2*p-y))

theorem mirror_translate (p h : ℝ) (B : ℝ → ℝ) (y : ℝ) :
    mirror p B (y+h) = mirror p B (2*p-h-y) := by
  simp only [mirror, show 2*p-(2*p-h-y) = y+h by ring, show 2*p-(y+h) = 2*p-h-y by ring,
    min_comm (y+h)]

private theorem mirror_order {p h : ℝ} (hh : 0 ≤ h) {B : ℝ → ℝ}
    (hm : MonotoneOn B (Iic p)) {y z : ℝ} (hyz : y ≤ z) (hs : y+z = 2*p-h) :
    mirror p B y ≤ mirror p B z := by
  have hy : y ≤ p := by linarith
  have hu : min z (2*p-z) ≤ p := by
    rcases le_total z p with hz|hz
    · exact (min_le_left _ _).trans hz
    · exact (min_le_right _ _).trans (by linarith)
  unfold mirror
  rw [min_eq_left (show y ≤ 2*p-y by linarith)]
  exact hm hy hu (le_min hyz (by linarith))

private theorem mirror_le {p : ℝ} {B : ℝ → ℝ} {y : ℝ}
    (hy : p ≤ y → B (2*p-y) ≤ B y) : mirror p B y ≤ B y := by
  unfold mirror
  rcases le_total y p with h|h
  · exact le_of_eq (congrArg B (min_eq_left (by linarith)))
  · rw [min_eq_right (show 2*p-y ≤ y by linarith)]
    exact hy h

private theorem measurable_interaction {A B : ℝ → ℝ}
    (ha : Measurable A) (hb : Measurable B) :
    Measurable (fun y => interaction (A y) (B y)) := by
  unfold interaction phi
  exact (((ha.add hb).mul (Real.measurable_log.comp (ha.add hb))).sub
    (ha.mul (Real.measurable_log.comp ha))).sub (hb.mul (Real.measurable_log.comp hb))

private theorem reflect_ae {r : ℝ} {P : ℝ → Prop}
    (hp : ∀ᵐ y : ℝ, P y) : ∀ᵐ y : ℝ, P (r-y) := by
  exact (Measure.measurePreserving_sub_left volume r).quasiMeasurePreserving.ae hp

private theorem integral_of_pair {F G : ℝ → ℝ} {r : ℝ}
    (hf : Integrable F) (hg : Integrable G)
    (hp : ∀ᵐ y : ℝ, F y + F (r-y) ≤ G y + G (r-y)) :
    (∫ y, F y) ≤ ∫ y, G y := by
  have h := integral_mono_ae (hf.add (hf.comp_sub_left r)) (hg.add (hg.comp_sub_left r)) hp
  simp only [Pi.add_apply, integral_add hf (hf.comp_sub_left r),
    integral_add hg (hg.comp_sub_left r), integral_sub_left_eq_self] at h
  linarith

/-- The integral comparison for separated densities. Here `p` lies in the
gap and `p-h` still lies strictly to the right of the left group. The two
almost-everywhere assumptions allow exceptional values at the poles. -/
theorem integral_interaction_le {p h : ℝ} (hh : 0 ≤ h)
    {A B : ℝ → ℝ} (hA : ∀ y, 0 ≤ A y) (hB : ∀ y, 0 ≤ B y)
    (ma : Measurable A) (mb : Measurable B)
    (ha : ∀ᵐ y : ℝ, y ≤ 2*p-h-y → A (2*p-h-y) ≤ A y)
    (hat : ∀ y, p ≤ y+h → A (y+h) ≤ A y)
    (hb : MonotoneOn B (Iic p))
    (hbr : ∀ᵐ y : ℝ, p ≤ y → B (2*p-y) ≤ B y)
    (hi : Integrable fun y => interaction (A y) (B y))
    (hj : Integrable fun y => interaction (A y) (B (y+h))) :
    (∫ y, interaction (A y) (B y)) ≤ ∫ y, interaction (A y) (B (y+h)) := by
  let r := 2*p-h
  let C := mirror p B
  have cm : Measurable C :=
    mb.comp (measurable_id.min (measurable_const.sub measurable_id))
  have cn (y) : 0 ≤ C y := hB _
  have cl : ∀ᵐ y : ℝ, C y ≤ B y := hbr.mono fun _ hy => mirror_le hy
  have ct : ∀ᵐ y : ℝ, C (y+h) ≤ B (y+h) :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae cl
  have inorm (a c d : ℝ) (ha' : 0 ≤ a) (hc : 0 ≤ c) (hd : c ≤ d) :
      ‖interaction a c‖ ≤ interaction a d := by
    have pos : 0 ≤ interaction a c := by
      simpa [interaction, phi] using mixed (le_refl 0) ha' (le_refl 0) hc
    rw [Real.norm_of_nonneg pos]
    simpa [interaction, phi] using mixed (le_refl 0) ha' hc hd
  have ic : Integrable (fun y => interaction (A y) (C y)) :=
    hi.mono' (measurable_interaction ma cm).aestronglyMeasurable
      (cl.mono fun y hy => inorm _ _ _ (hA y) (cn y) hy)
  have id' : Integrable (fun y => interaction (A y) (C (y+h))) :=
    hj.mono' (measurable_interaction ma (cm.comp (measurable_id.add measurable_const))).aestronglyMeasurable
      (ct.mono fun y hy => inorm _ _ _ (hA y) (cn (y+h)) hy)
  have hs : (∫ y, interaction (A y) (C y)) ≤ ∫ y, interaction (A y) (C (y+h)) := by
    apply integral_of_pair (r := r) ic id'
    filter_upwards [ha, reflect_ae (r := r) ha] with y hy hz
    have ce (x) : C (x+h) = C (r-x) := mirror_translate p h B x
    have rr : r-(r-y) = y := by ring
    rw [ce y, ce (r-y), rr]
    change y ≤ r-y → A (r-y) ≤ A y at hy
    change r-y ≤ r-(r-y) → A (r-(r-y)) ≤ A (r-y) at hz
    rw [rr] at hz
    rcases le_total y (r-y) with h₁|h₁
    · have h₂ : C y ≤ C (r-y) := mirror_order hh hb h₁ (by dsimp [r]; ring)
      simpa only [add_comm] using mixed (hA _) (hy h₁) (cn _) h₂
    · have h₂ : C (r-y) ≤ C y := mirror_order hh hb h₁ (by dsimp [r]; ring)
      exact mixed (hA _) (hz h₁) (cn _) h₂
  have hd : (∫ y, interaction (A (y+h)) (B (y+h)) - interaction (A (y+h)) (C (y+h))) ≤
      ∫ y, interaction (A y) (B (y+h)) - interaction (A y) (C (y+h)) := by
    apply integral_mono_ae ((hi.sub ic).comp_add_right h) (hj.sub id')
    filter_upwards [ct] with y hy
    simp only [Pi.sub_apply]
    rcases le_total p (y+h) with hp|hp
    · linarith only [mixed (hA _) (hat y hp) (cn _) hy]
    · have he : C (y+h) = B (y+h) := by
        unfold C mirror
        rw [min_eq_left (show y+h ≤ 2*p-(y+h) by linarith)]
      simp [he]
  rw [integral_add_right_eq_self
    (fun y => interaction (A y) (B y) - interaction (A y) (C y)) h,
    integral_sub hi ic, integral_sub hj id'] at hd
  linarith only [hs,hd]

end WeightedHilbert.Compression
