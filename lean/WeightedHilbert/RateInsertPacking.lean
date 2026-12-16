import WeightedHilbert.RateInsertCells

/-!
# Quantitative finite packing

The sum of scale times level is the factor by which the new pattern
contributes to the weight. Multiplying by the window length converts
this factor into a lower sum for the old exterior integral.
-/
noncomputable section
namespace WeightedHilbert.Rate.Insert
open Insertion Set Metric MeasureTheory

variable {X : State} {M : ℕ} {H d : ℝ} {T : Type} [Fintype T]

def factor (p : T → Cell) : ℝ := ∑ i, (p i).scale * (p i).level

lemma factor_nn (p : T → Cell) : 0 ≤ factor p :=
  Finset.sum_nonneg fun i _ => mul_nonneg (p i).scale_pos.le (p i).level_pos.le

lemma factor_upper {p : T → Cell} (pack : Packing X.family H d p) (hH : 0 < H) :
    2 * H * factor p ≤ X.V := by
  classical
  let f := fun i : T => ((p i).region H).indicator (fun _ => (p i).level)
  have hi : ∀ i ∈ Finset.univ, Integrable (f i) := fun i _ =>
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hle : ∀ z, ∑ i, f i z ≤ X.family.balance 0 z := by
    intro z
    by_cases hm : ∃ i, z ∈ (p i).region H
    · obtain ⟨i,hz⟩ := hm
      rw [Fintype.sum_eq_single i]
      · rw [show f i z = (p i).level from indicator_of_mem hz _,
          X.family.balance_out _ (pack.outside i hz)]
        exact (pack.bounds i z hz).1
      · exact fun j hj => indicator_of_notMem (disjoint_left.mp (pack.disj hj.symm) hz) _
    push Not at hm
    rw [Finset.sum_eq_zero (fun i _ => show f i z = 0 from indicator_of_notMem (hm i) _)]
    exact X.family.balance_nn z
  have hi' := integral_mono (integrable_finset_sum Finset.univ hi)
    (X.family.integrable_balance 0) hle
  rw [integral_finset_sum Finset.univ hi, X.family.integral_balance,
    zero_mul, sub_zero] at hi'
  apply le_trans _ hi'
  rw [factor, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => le_of_eq ?_
  unfold f Cell.region
  rw [integral_indicator measurableSet_closedBall, setIntegral_const,
    Real.volume_real_closedBall (mul_pos (p i).scale_pos hH).le, smul_eq_mul]
  ring

def cells (M : ℕ) (hw : 0 < wt X) (hH : 0 < H) : Piece X M × Fin M → Cell :=
  fun ⟨s,j⟩ => ⟨s.center j, s.radius/H, s.level j,
    div_pos (s.radius_pos (Nat.zero_lt_of_lt j.isLt)) hH, s.level_pos j hw⟩

variable (hw : 0 < wt X) (hH : 0 < H)

lemma region_cell (s : Piece X M) (j : Fin M) :
    (cells M hw hH (s,j)).region H = s.disk j := by
  change closedBall (s.center j) (s.radius/H*H) = _
  rw [div_mul_cancel₀ _ hH.ne']
  rfl

lemma cells_packing (M : ℕ) : Packing X.family H (distortion M) (cells M hw hH) where
  outside := by
    rintro ⟨s,j⟩
    rw [region_cell]
    exact s.disk_outside j
  bounds := by
    rintro ⟨s,j⟩ z hz
    rw [region_cell] at hz
    exact s.level_bounds j hz
  disj := by
    rintro ⟨s,i⟩ ⟨t,j⟩ h
    rw [region_cell,region_cell]
    by_cases he : s = t
    · subst t
      exact s.disk_disjoint j i (fun hij => h (by rw [hij]))
    exact (Piece.disjoint he).mono (s.disk_subset i) (t.disk_subset j)

lemma cells_lower (hM : 1 ≤ M) :
    X.V ≤ 2/(M:ℝ) * wt X + 256 * H * factor (cells M hw hH) := by
  apply (capture X hM).trans
  apply add_le_add le_rfl
  rw [factor, Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  let S := density X.family.x X.family.m s.midpoint
  have he : ∀ j : Fin M, s.radius * S ≤
      4 * H * ((cells M hw hH (s,j)).scale * (cells M hw hH (s,j)).level) := by
    intro j
    apply le_trans (mul_le_mul_of_nonneg_left (s.midpoint_bound j)
      (s.radius_pos hM).le)
    change s.radius * (4 * s.level j) ≤ 4*H * (s.radius/H*s.level j)
    exact le_of_eq (by field_simp)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, s.radius_mul hM, ← Finset.mul_sum] at h
  unfold S at h
  linarith only [h]

lemma cells_count (X : State) (hM : 1 ≤ M) :
    (Fintype.card (Piece X M × Fin M) : ℝ) ≤ 4 * (M:ℝ)^2 * size X := by
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, size]
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hn := (Piece.card X M).trans (marks_card X M)
  have hd : (Fintype.card (Piece X M) : ℝ) ≤
      (Fintype.card X.I:ℝ) * (M+1) + (Fintype.card X.I:ℝ) * (M+1) := by
    exact_mod_cast hn
  have hc : (Fintype.card (Piece X M) : ℝ) ≤ 4 * (M:ℝ) * Fintype.card X.I := by
    linarith only [hd,mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) (Fintype.card X.I))]
  exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg M)).trans_eq (by ring)

end WeightedHilbert.Rate.Insert
