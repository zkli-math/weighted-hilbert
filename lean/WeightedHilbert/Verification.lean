import WeightedHilbert.BoundaryEntry
import Arithmetic.TabVerification
import WeightedHilbert.TabCertificate
import WeightedHilbert.TabIntegralTable
import WeightedHilbert.RegularMass
import Arithmetic.RegularVerification
import WeightedHilbert.RegularGridSweep
import WeightedHilbert.RegularEntrance

/-!
# Soundness of the two computational tests

For any strings of input data, and for any proposed mesh size, acceptance
of both Boolean tests implies the desired conclusion for all finite
configurations. The two data evaluations are isolated in Verified.
-/

noncomputable section
open Set
namespace WeightedHilbert

open Boundary Strings

variable {a μ : ℝ} {m : ℕ}

namespace Tab.Data

private theorem check_layout (s : Steps) (d : Layout) (Y : List ℚ)
    (hA : d.A = s.A) (hC : d.C = s.C)
    (ht : verifyLayout s d Y = true) (h : TestPoint a) :
    EndValid d.ends (knots d.X) ∧ lineCheck d.X d.Z[1]!.toList = true ∧
    TableCertificate (scaleEnds (factor a) (liftEnds d.ends)) tabLevel := by
  simp only [verifyLayout,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨hs,hY⟩,h12⟩,h4⟩ := ht
  have hc := Layout.coherent (Bool.and_eq_true_iff.mp h12).1
  exact ⟨hc.ends_valid,hc.ends 1 (by decide),
    table_of_checks d s.mesh s.key s.low (s.J d.rev 1) Y (s.J d.rev)
      (s.stepData hs hA hC) (s.atOne hs) (s.chords hs hY) h12 h4
      (Boundary.one_le h) (Boundary.budget h)⟩

/-- The ordinary checker supplies the common end data as well as all
the nonregular lists, including the two orientations of every gap. -/
theorem sound {f : Files} (ht : verify f = true) (h : TestPoint a) :
    EndValid raw (knots X) ∧ lineCheck X Z1.toList = true ∧
    TableCertificate (actual a) tabLevel := by
  let d := decode f
  let s := d.steps
  exact check_layout s (d.layout s.A s.C) d.Y rfl rfl ht h

end Tab.Data

namespace Regular
open RegularGrid

/-- Keep the actual solution determining each regular row. We use the
strict differential estimate once more when measuring changes of spacing. -/
structure ModelRows (E : Ends) (a : ℝ) {n : ℕ} (v : Fin n → ℂ) : Prop where
  solution : Q n a (regularLevel n a) v = 1
  maximal : IsPhaseMax (grid n) 1 v
  pos : ∀ i, 0 < mass v i
  smooth : ∀ i j : Fin n, i.val + 1 = j.val →
    RegularChanges.Smooth (mass v) (2 * Real.pi * a) i j
  rows : RegularRows E (regularLevel n a) (ray (mass v) (2 * Real.pi * a))

def AllModels (E : Ends) (a : ℝ) : Prop :=
  ∀ n : ℕ, 33 ≤ n → n ≤ 55 → ∃ v : Fin n → ℂ, ModelRows E a v

private theorem regular_length {n : ℕ} (hn : 33 ≤ n) (hn' : n ≤ 55)
    (h : TestPoint a) (he : Tab.EndValid raw (Tab.knots Tab.Data.X))
    (hl : Tab.lineCheck Tab.Data.X Tab.Data.Z1.toList = true)
    {Y : Array Cell} (hs : setupOK Y (precompute Y) = true)
    (ht : checkLength (precompute Y) n = true) :
    ∃ v : Fin n → ℂ, ModelRows (actual a) a v := by
  simp only [checkLength,RegularMoment.produce_eq,Bool.and_eq_true] at ht
  obtain ⟨hr,hc⟩ := ht
  obtain ⟨u,hu,_⟩ := Q_solve hn hn' h
  have hmax := phase_max_of_solution (Q_bound hn hn' h) (Q_cauchy hu)
  have hm := Q_masses_pos hn hn' h hu
  have hb := Q_masses hn hn' h hu
  have href := Q_symmetry hn hn' h hu
  obtain ⟨hsmooth,hbroad⟩ := sweep_checked (raw := raw)
    hn' hmax hm href hb (contains_D h) hr hs hc limit_le (price_bound hl)
  exact ⟨u,hu,hmax,hm,hsmooth,RegularEntrance.rows_checked hn hn' h hu hm
    (Boundary.common h he) (reserve h) (fun z hz => he.le_scaled (one_le h) 1 hz)
    (lift a) hsmooth hbroad⟩

theorem detail (ht : verify m = true) (h : TestPoint a)
    (he : Tab.EndValid raw (Tab.knots Tab.Data.X))
    (hl : Tab.lineCheck Tab.Data.X Tab.Data.Z1.toList = true) :
    AllModels (actual a) a := by
  intro n hn hn'
  simp only [verify,Bool.and_eq_true,List.all_eq_true] at ht
  exact regular_length hn hn' h he hl ht.1 (ht.2 n (by rw [List.mem_range'_1]; omega))

theorem sound (ht : verify m = true) (h : TestPoint a)
    (he : Tab.EndValid raw (Tab.knots Tab.Data.X))
    (hl : Tab.lineCheck Tab.Data.X Tab.Data.Z1.toList = true) :
    PreciseCertificate (actual a) a := by
  intro n hn hn'
  obtain ⟨v,hv⟩ := detail ht h he hl n hn hn'
  exact ⟨_,hv.rows⟩

end Regular

theorem models_of_checks {f : Tab.Data.Files} (h : TestPoint a)
    (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true) :
    Regular.AllModels (actual a) a :=
  Regular.detail hr h (Tab.Data.sound ht h).1 (Tab.Data.sound ht h).2.1

theorem certificates_of_checks {f : Tab.Data.Files} (h : TestPoint a)
    (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true) :
    Certificates a (actual a) := by
  obtain ⟨he,hl,hc⟩ := Tab.Data.sound ht h
  exact ⟨Boundary.common h he,lift a,Regular.sound hr h he hl,hc⟩

/-- The full implication, with no assumption about any Python program,
numerical library or implementation of a real transcendental function. -/
theorem optimal_of_checks {f : Tab.Data.Files} (hr : Regular.verify m = true)
    (ht : Tab.Data.verify f = true) :
    IsLeast {c : ℝ | Works c} answer := by
  obtain ⟨a,h⟩ := crossing_exists
  exact least_of_certificates h (certificates_of_checks h.test hr ht)

theorem lengths_of_checks {f : Tab.Data.Files} (hr : Regular.verify m = true)
    (ht : Tab.Data.verify f = true) (h : Crossing a μ) (n : ℕ) (hn : 0 < n) :
    curve n a ≤ μ ∧ (curve n a = μ ↔ n = 42 ∨ n = 43) :=
  active_lengths_of_certificates h (certificates_of_checks h.test hr ht) n hn

end WeightedHilbert
