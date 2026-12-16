import WeightedHilbert.AllowanceProgression

/-!
# The exact constant in the stronger inequality near the crossing

Apply the insertion principle with the two allowances retained.
Testing a padded progression at its own maximizing vector determines
the exterior coefficient by the opposite signs of the two slopes.
-/
noncomputable section
open Filter Topology
namespace WeightedHilbert.Extension
open Insertion Mixture

variable {a c μ s t : ℝ} {m : ℕ} {data : Tab.Data.Files} {L : Fee}

theorem Ready.slope (hs : Ready L s) (hl : Sound t L) (ht : TestPoint t)
    {n : ℕ} (hn : n = 42 ∨ n = 43) : (s-t)*speed n t ≤ 0 := by
  have h₁ := hs.progression hl ht hn (vector n t)
  have h₂ := energy_at hn ht
  rw [speed,← mul_div_assoc]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (total_pos hn ht).le
  unfold total at h₂
  linarith only [h₁,h₂]

theorem Sound.ready (hl : Sound t L) (ht : TestPoint t) : Ready L t := by
  obtain ⟨s,_,hs⟩ := hl.exists_ready ht
  obtain ⟨hp,hn⟩ := signs ht
  have he : s = t := by
    rcases lt_trichotomy s t with h|h|h
    · exact False.elim ((mul_pos_of_neg_of_neg (sub_neg.mpr h) hn).not_ge
        (hs.slope hl ht (Or.inr rfl)))
    · exact h
    · exact False.elim ((mul_pos (sub_pos.mpr h) hp).not_ge (hs.slope hl ht (Or.inl rfl)))
  rwa [← he]

theorem strong_of_checks (hr : Regular.verify m = true) (hd : Tab.Data.verify data = true)
    (ht : TestPoint t) : Strong t (envelope t) := by
  have hl := local_sound hr hd ht
  have he : Ready (localFee t) t := hl.ready ht
  have hh : UnitEstimate t (envelope t) := Ready.ordinary he hl ht
  intro I _ x b hb u
  exact hh.strong phaseIdentity phaseMaximum ht.pos.le x b hb u

theorem strong_iff_of_checks (hr : Regular.verify m = true) (hd : Tab.Data.verify data = true)
    (ht : TestPoint t) : Strong t c ↔ envelope t ≤ c := by
  refine ⟨fun h => envelope_bound_iff.mpr h.twoBound,?_⟩
  intro hc I _ x b hb u
  refine (strong_of_checks hr hd ht x b hb u).trans (mul_le_mul_of_nonneg_right hc ?_)
  exact Finset.sum_nonneg fun i _ => div_nonneg (mass_nonneg _ _) (hb.pos i).le

lemma branch (h : Crossing a μ) (ht : TestPoint t) :
    envelope t = if t ≤ a then curve 43 t else curve 42 t := by
  obtain ⟨hp,hn⟩ := signs h.test
  obtain ⟨hp',hn'⟩ := signs ht
  unfold envelope
  split
  · rename_i ha
    have h₁ := support (Or.inl rfl) ht h.pos
    have h₂ := support (Or.inr rfl) h.test ht.pos
    rw [h.left] at h₁
    rw [h.right] at h₂
    apply max_eq_right
    linarith only [h₁,h₂,
      mul_nonneg (sub_nonneg.mpr ha) hp'.le,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha) hn.le]
  · rename_i hs
    have ha := (not_le.mp hs).le
    have h₁ := support (Or.inl rfl) h.test ht.pos
    have h₂ := support (Or.inr rfl) ht h.pos
    rw [h.left] at h₁
    rw [h.right] at h₂
    apply max_eq_left
    linarith only [h₁,h₂,
      mul_nonneg (sub_nonneg.mpr ha) hp.le,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha) hn'.le]

theorem branches_of_checks (hr : Regular.verify m = true) (hd : Tab.Data.verify data = true)
    (h : Crossing a μ) :
    ∀ᶠ t in 𝓝 a, 0 < t ∧ ∀ c : ℝ,
      Strong t c ↔ (if t ≤ a then curve 43 t else curve 42 t) ≤ c := by
  filter_upwards [h.near] with t ht
  exact ⟨ht.pos,fun _ => by rw [strong_iff_of_checks hr hd ht,branch h ht]⟩

end WeightedHilbert.Extension
