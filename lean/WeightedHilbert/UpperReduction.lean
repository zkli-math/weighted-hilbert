import WeightedHilbert.StringsAssignments
import WeightedHilbert.StoppingBound
import WeightedHilbert.Compression
import WeightedHilbert.RegularPencil
import WeightedHilbert.Reserve
import WeightedHilbert.LowerBound

/-!
# From the two sets of local estimates to the sharp constant

These implications are independent of the numerical checks. The strict
saving on the tabulated strings also rules out every progression length
outside the regular range. Inside it, the short positivity checks suffice.
-/

noncomputable section
open Set
namespace WeightedHilbert

open Strings

variable {a μ : ℝ} {E : Ends}

theorem Strings.TableCertificate.increase {c d : ℝ}
    (h : TableCertificate E c) (hcd : c ≤ d) : TableCertificate E d := by
  intro n i j g hn hn' hl hg
  obtain ⟨r,l,ht,he⟩ := h n i j g hn hn' hl hg
  exact ⟨r,l,
    ⟨ht.goodR,ht.goodL,ht.slopeR,ht.slopeL,
      fun k => (ht.budget k).trans (mul_le_mul_of_nonneg_left hcd (by positivity)),
      ht.left,ht.right,ht.next⟩,he⟩

/-- Retain the precise cost at all 23 lengths. -/
def Strings.PreciseCertificate (E : Ends) (a : ℝ) : Prop :=
  ∀ n : ℕ, 33 ≤ n → n ≤ 55 → ∃ r : Fin n → Stopping.Ray, RegularRows E (regularLevel n a) r

lemma Strings.PreciseCertificate.regular (h : PreciseCertificate E a) (hc : TestPoint a) :
    RegularCertificate E (envelope a) := by
  intro n hn hn'
  obtain ⟨r,hr⟩ := h n hn hn'
  have hb := hc.level_le n
  exact ⟨r,hr.good,hr.slope,
    fun i => (hr.budget i).trans (mul_le_mul_of_nonneg_left hb (by positivity)),
    hr.last,hr.entry,hr.next⟩

/-- The remaining estimates are properties of two specific families of rays. -/
structure Certificates (a : ℝ) (E : Ends) : Prop where
  common : Common E (2*Real.pi*a)
  lift : ∀ z ∈ Icc (0:ℝ) (1/1000), (1-z)*E.Z 1 z = 2*Real.pi*a
  precise : PreciseCertificate E a
  table : TableCertificate E tabLevel

theorem envelope_of_certificates (h : TestPoint a) (t : Certificates a E) :
    Works (envelope a) := by
  apply works_of_compressed phaseIdentity phaseMaximum
  apply Stopping.compressedBound phaseIdentity phaseMaximum
  exact assignments t.common (t.precise.regular h) (t.table.increase h.le_envelope)

theorem upper_bound_of_certificates (h : Crossing a μ) (t : Certificates a E) :
    Works μ := by
  rw [← h.at_min]
  exact envelope_of_certificates h.test t

/-- Optimality for all finite sets, including any number of unequal gaps. -/
theorem least_of_certificates (h : Crossing a μ) (t : Certificates a E) :
    IsLeast {c : ℝ | Works c} μ :=
  ⟨upper_bound_of_certificates h t,fun _ hc => h.lower hc⟩

theorem strict_curve {n : ℕ} (hn : 0 < n) (h : Pencil.Strict n a μ) :
    curve n a < μ := by
  obtain ⟨u,hu,he,_⟩ := curve_attained hn a
  change ∑ i, mass u i = 1 at hu
  have hnz : u ≠ 0 := by
    intro hz
    simp [hz] at hu
  rw [he]
  simpa only [hu,mul_one] using h u hnz

theorem inactive_level (h : TestPoint a) (t : Certificates a E)
    {n : ℕ} (hn : 0 < n) (h₁ : n ≠ 42) (h₂ : n ≠ 43) :
    curve n a ≤ tabLevel := by
  by_cases hreg : 33 ≤ n ∧ n ≤ 55
  · have hlt := strict_curve hn (Regular.strict_level hreg.1 hreg.2 h₁ h₂ h)
    rw [regularLevel,if_neg (not_or.mpr ⟨h₁,h₂⟩)] at hlt
    exact hlt.le
  · exact (modelBound_iff hn).mp (Reserve.outside_bound t.common t.table t.lift hn hreg)

theorem inactive_curve (h : Crossing a μ) (t : Certificates a E)
    {n : ℕ} (hn : 0 < n) (h₁ : n ≠ 42) (h₂ : n ≠ 43) :
    curve n a < μ :=
  (inactive_level h.test t hn h₁ h₂).trans_lt h.tab_lt

theorem active_lengths_of_certificates (h : Crossing a μ) (t : Certificates a E)
    (n : ℕ) (hn : 0 < n) :
    curve n a ≤ μ ∧ (curve n a = μ ↔ n = 42 ∨ n = 43) := by
  by_cases h₁ : n = 42
  · subst n; simp [h.left]
  by_cases h₂ : n = 43
  · subst n; simp [h.right]
  have ht := inactive_curve h t hn h₁ h₂
  exact ⟨ht.le, iff_of_false ht.ne (not_or.mpr ⟨h₁,h₂⟩)⟩

end WeightedHilbert
