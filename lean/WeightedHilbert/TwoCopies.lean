import WeightedHilbert.MarkedPieces

/-!
# Two copies at unit background

Occupied lengths add. The entropy of the union is at least the sum
of the two entropies. To bound the exterior integral from below
we can count just the contribution from within each of two disjoint
intervals containing the copies.
-/
noncomputable section
open MeasureTheory Metric Filter Set
namespace WeightedHilbert.Insertion

variable {I J : Type} [Fintype I] [Fintype J]

namespace Cell

theorem integral_pull (p : Cell) (f : ℝ → ℝ) :
    (∫ z, f (p.pull z)) = p.scale * ∫ z, f z := by
  unfold pull
  rw [integral_sub_right_eq_self (fun z => f (z / p.scale)) p.center,
    Measure.integral_comp_div,abs_of_pos p.scale_pos,smul_eq_mul]

variable (p : Cell) (X : Family I)

omit [Fintype I] in
theorem length_relocated : spanLength (p.relocate X).x (p.relocate X).b =
    p.scale * spanLength X.x X.b := by
  let f := (occupied X.x X.b).indicator (fun _ => (1:ℝ))
  have he : (fun z => f (p.pull z)) =
      (occupied (p.relocate X).x (p.relocate X).b).indicator (fun _ => (1:ℝ)) := by
    ext z
    by_cases hz : z ∈ occupied (p.relocate X).x (p.relocate X).b
    · simp only [f,indicator_of_mem hz,indicator_of_mem ((p.mem_relocated X).mp hz)]
    · simp only [f,indicator_of_notMem hz,indicator_of_notMem (mt (p.mem_relocated X).mpr hz)]
  have h := p.integral_pull f
  rw [he] at h
  simp only [f,integral_indicator (occupied_measurable _ _),setIntegral_const,
    smul_eq_mul,mul_one] at h
  exact h

theorem energy_relocated (hp : p.level = 1) :
    energy (p.relocate X).x (p.relocate X).m 1 = p.scale * energy X.x X.m 1 := by
  have he (z : ℝ) : entropy (p.relocate X).x (p.relocate X).m 1 z =
      entropy X.x X.m 1 (p.pull z) := by simpa only [hp,one_mul] using p.entropy_relocated X z
  unfold energy
  simp_rw [he]
  rw [p.integral_pull,mul_div_assoc]

theorem lower_contribution {R : ℝ} {z : ℝ} (hz : z ∈ p.region R) :
    p.contribution R (X.balance 0) z = (p.relocate X).balance 0 z := by
  rw [Cell.contribution_in hz]
  by_cases he : z ∈ occupied (p.relocate X).x (p.relocate X).b
  · rw [Family.balance_in _ _ he,Family.balance_in _ _ ((p.mem_relocated _).mp he)]
    simp
  · rw [Family.balance_out _ _ he,Family.balance_out _ _ (mt (p.mem_relocated _).mpr he),
      density_relocated]

end Cell

namespace Family

variable (X : Family I) (Y : Family J)
    (hd : Disjoint (occupied X.x X.b) (occupied Y.x Y.b))

def pair := X.join (fun _ : Unit => Y) (fun _ => hd) (fun _ _ h => (h rfl).elim)

omit [Fintype I] [Fintype J] in
theorem pair_occupied : occupied (X.pair Y hd).x (X.pair Y hd).b =
    occupied X.x X.b ∪ occupied Y.x Y.b := by
  ext z
  simp only [pair,mem_join,exists_const,mem_union]

theorem pair_density (z : ℝ) :
    density (X.pair Y hd).x (X.pair Y hd).m z = density X.x X.m z + density Y.x Y.m z := by
  simp [pair,density_join]

theorem pair_length : spanLength (X.pair Y hd).x (X.pair Y hd).b =
    spanLength X.x X.b + spanLength Y.x Y.b := by
  unfold spanLength
  rw [pair_occupied,measureReal_union hd (occupied_measurable _ _)
    (occupied_bounded _ _).measure_lt_top.ne (occupied_bounded _ _).measure_lt_top.ne]

theorem pair_pieces {p q : ℝ} (hx : Pieces X p 0) (hy : Pieces Y 0 q) :
    Pieces (X.pair Y hd) p q := by
  simpa only [pair,Finset.sum_const_zero,add_zero,zero_add,Fintype.sum_unique] using
    hx.join (fun _ : Unit => hy) (fun _ => hd) (fun _ _ h => (h rfl).elim)

theorem pair_energy : energy X.x X.m 1 + energy Y.x Y.m 1 ≤
    energy (X.pair Y hd).x (X.pair Y hd).m 1 := by
  have hi (X : Family I) := entropy_integrable phaseIdentity phaseMaximum
    X.adm.injective X.nn (zero_le_one : (0:ℝ) ≤ 1)
  have hj := entropy_integrable phaseIdentity phaseMaximum Y.adm.injective Y.nn
    (zero_le_one : (0:ℝ) ≤ 1)
  have hk := entropy_integrable phaseIdentity phaseMaximum (X.pair Y hd).adm.injective
    (X.pair Y hd).nn (zero_le_one : (0:ℝ) ≤ 1)
  rw [energy,energy,energy,← add_div,← integral_add (hi X) hj]
  refine div_le_div_of_nonneg_right (integral_mono ((hi X).add hj) hk ?_) (by positivity)
  intro z
  have hs : (∑ i, phi (pole (X.pair Y hd).x (X.pair Y hd).m i z)) =
      (∑ i, phi (pole X.x X.m i z)) + ∑ j, phi (pole Y.x Y.m j z) := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    rfl
  have hm := phi_increment_mono zero_le_one
    (le_add_of_nonneg_right (density_nonneg X.x X.nn z)) (density_nonneg Y.x Y.nn z)
  simp only [entropy,pair_density,hs,← add_assoc]
  linarith only [hm]

theorem pair_balance_left {z : ℝ} (hz : z ∉ occupied Y.x Y.b) :
    X.balance 0 z ≤ (X.pair Y hd).balance 0 z := by
  by_cases he : z ∈ occupied X.x X.b
  · rw [balance_in _ _ he,balance_in _ _ (by rw [pair_occupied];exact Or.inl he)]
  · rw [balance_out _ _ he,balance_out _ _ (by rw [pair_occupied];simp [he,hz]),
      pair_density]
    exact le_add_of_nonneg_right (density_nonneg _ Y.nn _)

theorem pair_balance_right {z : ℝ} (hz : z ∉ occupied X.x X.b) :
    Y.balance 0 z ≤ (X.pair Y hd).balance 0 z := by
  by_cases he : z ∈ occupied Y.x Y.b
  · rw [balance_in _ _ he,balance_in _ _ (by rw [pair_occupied];exact Or.inr he)]
  · rw [balance_out _ _ he,balance_out _ _ (by rw [pair_occupied];simp [he,hz]),
      pair_density]
    exact le_add_of_nonneg_left (density_nonneg _ X.nn _)

end Family

end WeightedHilbert.Insertion
