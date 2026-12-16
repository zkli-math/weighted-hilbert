import Mathlib.Data.Fintype.Sort
import WeightedHilbert.CompressionGaps

/-!
# Reduction to ordered configurations with closed gaps

Section 6.1 of the manuscript is implemented by the reflection argument in
`CompressionReflection`, translation in `CompressionShift`, and the induction
in `CompressionGaps`. This file transports the result to any finite index
type and applies the phase identity.
-/
noncomputable section
namespace WeightedHilbert
namespace Compression

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x b : ι → ℝ}

omit [Fintype ι] [Fintype κ] in
theorem nearest_comp (e : κ ≃ ι) (hb : Nearest x b) :
    Nearest (x ∘ e) (b ∘ e) := by
  refine ⟨⟨fun i => hb.pos (e i), fun i j hij =>
    hb.sep (e i) (e j) (e.injective.ne hij)⟩,?_⟩
  intro i
  obtain ⟨a,hne,he⟩ := hb.attains (e i)
  obtain ⟨j,rfl⟩ := e.surjective a
  exact ⟨j,fun hij => hne (congrArg e hij),he⟩

theorem energy_comp (e : κ ≃ ι) (x m : ι → ℝ) (s : ℝ) :
    energy (x ∘ e) (m ∘ e) s = energy x m s := by
  have he : entropy (x ∘ e) (m ∘ e) s = entropy x m s := by
    funext y
    unfold entropy density
    rw [← e.sum_comp (fun i => pole x m i y),
      ← e.sum_comp (fun i => phi (pole x m i y))]
    rfl
  unfold energy
  rw [he]

theorem weight_comp (e : κ ≃ ι) (b m : ι → ℝ) :
    weight (b ∘ e) (m ∘ e) = weight b m :=
  e.sum_comp (fun i => m i / b i)

/-- Sort by the site coordinates, including every zero-mass site. -/
theorem exists_increasing (hx : Function.Injective x) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, StrictMono (x ∘ e) := by
  letI := LinearOrder.lift' x hx
  let e := monoEquivOfFin ι rfl
  refine ⟨e.toEquiv,?_⟩
  intro i j hij
  exact e.strictMono hij

/-- The compressed entropy bound gives the fixed-mass bound on any
finite configuration with true nearest spacings. -/
theorem energy_le_of_compressed {c : ℝ} (hid : PhaseIdentity) (hmax : PhaseMaximum)
    (hc : CompressedBound c) (hb : Nearest x b) {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) :
    energy x m 0 ≤ c * weight b m := by
  obtain ⟨e,he⟩ := exists_increasing hb.toAdmissible.injective
  have hm' : ∀ i, 0 ≤ (m ∘ e) i := fun i => hm (e i)
  obtain ⟨z,hz,hzb,hzclosed,hle⟩ :=
    exists_closed hid hmax he (nearest_comp e hb) hm'
  rw [← energy_comp e,← weight_comp e]
  exact hle.trans (hc _ z _ hz hzb hzclosed _ hm')

end Compression

/-- Sufficiency of the entropy bound on ordered configurations whose
consecutive gaps equal the larger of the two endpoint spacings. -/
theorem works_of_compressed {c : ℝ} (hid : PhaseIdentity) (hmax : PhaseMaximum)
    (hb : CompressedBound c) : Works c := by
  intro ι _ x b hn u
  exact (abs_H_le_energy hid hmax hn.toAdmissible.injective u).trans
    (Compression.energy_le_of_compressed hid hmax hb hn (mass_nonneg u))

end WeightedHilbert
