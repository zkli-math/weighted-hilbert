import WeightedHilbert.RatePlacePowers

/-!
# Elementary interval length comparisons

The first finds a new centre outside finitely many forbidden intervals.
The second counts separated points in a distance shell by taking disjoint
intervals of the common separation length.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Rate.Placing

variable {I : Type} {S : Finset I}

theorem slot (t d : I → ℝ) {H : ℝ} (hd : ∀ i, 0 ≤ d i) (hh : 0 < H)
    (hs : ∑ i ∈ S, d i ≤ H/8) :
    ∃ x : ℝ, |x| ≤ H/4 ∧ ∀ i ∈ S, d i ≤ |x-t i| := by
  by_contra! h
  let J : I → Set ℝ := fun i => Ioo (t i - d i) (t i + d i)
  have hsub : Ioo (-(H/4)) (H/4) ⊆ ⋃ i ∈ S, J i := by
    intro x hx
    obtain ⟨i,hi,hd'⟩ := h x (abs_le.mpr ⟨hx.1.le,hx.2.le⟩)
    obtain ⟨h1,h2⟩ := abs_lt.mp hd'
    exact mem_iUnion₂.mpr ⟨i,hi,by exact ⟨by linarith,by linarith⟩⟩
  have hv (i : I) : volume.real (J i) = 2*d i := by
    unfold J
    rw [Real.volume_real_Ioo, max_eq_left (by linarith [hd i])]
    ring
  have hb := measureReal_biUnion_finset_le (μ := volume) S J
  have hfin : volume (⋃ i ∈ S, J i) ≠ ⊤ := by
    exact (measure_biUnion_lt_top S.finite_toSet (f := J) (fun _ _ => measure_Ioo_lt_top)).ne
  have htot := (measureReal_mono hsub hfin).trans hb
  simp only [Real.volume_real_Ioo, hv, ← Finset.mul_sum] at htot
  linarith [le_max_left (H/4 - -(H/4)) 0]

theorem count_close (x : ℝ) (t : I → ℝ) {δ D : ℝ} (hδ : 0 < δ) (hD : 0 < D)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |t i - t j|)
    (hnear : ∀ i ∈ S, |x - t i| < 2*D) :
    (S.card : ℝ) * δ ≤ 4*D + δ := by
  let J : I → Set ℝ := fun i => Ioo (t i) (t i + δ)
  have hj : (S : Set I).PairwiseDisjoint J := by
    intro i hi j hj hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨h1,h2⟩ := hz
    obtain ⟨h3,h4⟩ := hz'
    exact (not_lt_of_ge (hsep i hi j hj hne)) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  have hsub : (⋃ i ∈ S, J i) ⊆ Ioo (x-2*D) (x+2*D+δ) := by
    intro z hz
    obtain ⟨i,hi,h1,h2⟩ := mem_iUnion₂.mp hz
    obtain ⟨h3,h4⟩ := abs_lt.mp (hnear i hi)
    exact ⟨by linarith,by linarith⟩
  have hv (i : I) : volume.real (J i) = δ := by
    unfold J
    rw [Real.volume_real_Ioo, max_eq_left (by linarith)]
    ring
  have htot := measureReal_mono (μ := volume) hsub measure_Ioo_lt_top.ne
  rw [measureReal_biUnion_finset hj (fun i _ => measurableSet_Ioo)
    (fun _ _ => measure_Ioo_lt_top.ne), Real.volume_real_Ioo, max_eq_left (by linarith)] at htot
  simp only [hv, Finset.sum_const, nsmul_eq_mul] at htot
  linarith

end WeightedHilbert.Rate.Placing
