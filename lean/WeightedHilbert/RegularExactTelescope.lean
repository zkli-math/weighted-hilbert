import WeightedHilbert.RegularProfilesRecursion

/-!
# The exact probabilities of all visits

Visit the sites in strictly increasing order of d. A positive density p
is assigned to each site and a unit reserve remains at the end. The total
logarithmic cost and every individual charge telescope simultaneously.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators
namespace WeightedHilbert.Regular

open Stopping
variable {n : ℕ}

theorem telescope {ι : Type} (s : Finset ι) (d p a : ι → ℝ)
    (hd : Function.Injective d) (hp : ∀ i, 0 < p i)
    (ha : ∀ i ∈ s, a i = passLog s d p i) :
    (∑ i ∈ s, a i) = Real.log (1 + ∑ i ∈ s, p i) ∧
    ∀ i ∈ s, charge s d a i = Real.log ((1 + ∑ j ∈ s, p j) / p i) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨k, hk, hmin⟩ := s.exists_min_image d h
    have hlt (i) (hi : i ∈ s.erase k) : d k < d i := by
      refine lt_of_le_of_ne (hmin i (Finset.mem_of_mem_erase hi)) ?_
      exact fun e => (Finset.mem_erase.mp hi).1 (hd e.symm)
    have hrest : ∀ i ∈ s.erase k, a i = passLog (s.erase k) d p i := by
      intro i hi
      rw [ha i (Finset.mem_of_mem_erase hi)]
      unfold passLog later
      rw [← Finset.add_sum_erase s (fun j => if d i < d j then p j else 0) hk,
        if_neg (not_lt_of_ge (hlt i hi).le), zero_add]
    obtain ⟨h₁,h₂⟩ := ih (s.erase k) (s.erase_ssubset hk) hrest
    let b := 1 + ∑ j ∈ s.erase k, p j
    have hb : 0 < b := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun j _ => (hp j).le)
    have ht : 1 + ∑ i ∈ s, p i = b + p k := by
      rw [← Finset.sum_erase_add s p hk, ← add_assoc]
    have he : later s d p k = ∑ j ∈ s.erase k, p j := by
      unfold later
      rw [← Finset.add_sum_erase s _ hk, if_neg (lt_irrefl _), zero_add]
      exact Finset.sum_congr rfl fun i hi => if_pos (hlt i hi)
    have hak : a k = Real.log (1 + p k / b) := by rw [ha k hk, passLog, he]
    have hak' : a k = Real.log (b + p k) - Real.log b := by
      rw [hak, ← Real.log_div (add_pos hb (hp k)).ne' hb.ne', add_div, div_self hb.ne']
    constructor
    · rw [← Finset.add_sum_erase s a hk, hak', h₁, ht, sub_add_cancel]
    · intro i hi
      rw [ht]
      by_cases e : i = k
      · subst i
        have hz : (∑ j ∈ s, if d j < d k then a j else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => if_neg (not_lt_of_ge (hmin j hj))
        rw [charge, hz, add_zero, hak, F_log_ratio (hp k) hb]
      · have hi' := Finset.mem_erase.mpr ⟨e, hi⟩
        have hc : charge s d a i = a k + charge (s.erase k) d a i := by
          unfold charge
          rw [← Finset.add_sum_erase s (fun j => if d j < d i then a j else 0) hk,
            if_pos (hlt i hi'), add_left_comm]
        rw [hc, hak', h₂ i hi']
        change Real.log (b + p k) - Real.log b + Real.log (b / p i) = _
        rw [Real.log_div hb.ne' (hp i).ne', Real.log_div (add_pos hb (hp k)).ne' (hp i).ne']
        ring

/-- Both directions have the same formula after reversing the indexing. -/
lemma exponent_passLog {m : Fin n → ℝ} (href : ∀ i, m i.rev = m i)
    (D : ℝ) (i : Fin n) (y : ℝ) (hy : y ≠ grid n i) :
    exponent (ray m D i) (ray m D i.rev) 1 1 (grid n i) 1 y =
      passLog Finset.univ (fun j => |y - grid n j|) (fun j => pole (grid n) m j y) i := by
  rcases lt_or_gt_of_ne hy with h|h
  · let v := grid n i - y
    have hv : 0 < v := sub_pos.mpr h
    have he (j : Fin n) : grid n i.rev + v - grid n j.rev = -(y - grid n j) := by
      rw [grid_rev, grid_rev]
      dsimp [v]
      ring
    have hp (j : Fin n) :
        pole (grid n) m j.rev (grid n i.rev + v) = pole (grid n) m j y := by
      rw [pole, he, neg_sq, href, pole]
    rw [exponent, if_neg (not_lt_of_ge h.le), if_pos h, div_one, k_one,
      K_at m i.rev hv, passLog, passLog, hp]
    have hs :
        later Finset.univ (fun j => |grid n i.rev + v - grid n j|)
          (fun j => pole (grid n) m j (grid n i.rev + v)) i.rev =
        later Finset.univ (fun j => |y - grid n j|) (fun j => pole (grid n) m j y) i := by
      symm
      unfold later
      refine Fintype.sum_equiv Fin.revPerm _ _ ?_
      intro j
      change (if |y - grid n i| < |y - grid n j| then pole (grid n) m j y else 0) =
        (if |grid n i.rev + v - grid n i.rev| < |grid n i.rev + v - grid n j.rev| then
          pole (grid n) m j.rev (grid n i.rev + v) else 0)
      rw [he, he, abs_neg, abs_neg, hp]
    rw [hs]
  · rw [exponent, if_pos h, div_one, k_one, K_at m i (sub_pos.mpr h), add_sub_cancel]

def unitExponent (m : Fin n → ℝ) (D : ℝ) (i : Fin n) (y : ℝ) : ℝ :=
  exponent (ray m D i) (ray m D i.rev) 1 1 (grid n i) 1 y

def unitCharge (m : Fin n → ℝ) (D : ℝ) (i : Fin n) : ℝ → ℝ :=
  siteCharge (grid n) 1 (ray m D) (fun j => ray m D j.rev) 1 1 i

theorem exact_visits {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (href : ∀ i, m i.rev = m i) (D : ℝ) :
    ∀ᵐ y : ℝ,
      (∑ i, unitExponent m D i y) = Real.log (1 + density (grid n) m y) ∧
      ∀ i, unitCharge m D i y =
        Real.log ((1 + density (grid n) m y) / pole (grid n) m i y) := by
  filter_upwards [ae_distinct (grid_order n).injective] with y hy
  have hp (i : Fin n) : 0 < pole (grid n) m i y :=
    div_pos (hm i) (sq_pos_of_ne_zero (sub_ne_zero.mpr (hy.2 i)))
  have h := telescope Finset.univ _ _ (fun i => unitExponent m D i y) hy.1 hp
    (fun i _ => exponent_passLog href D i y (hy.2 i))
  exact ⟨h.1, fun i => h.2 i (Finset.mem_univ i)⟩

/-- The zeroth moment of the two rays issued from one site. -/
def moment (m : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∫ v in Ioi (0 : ℝ), K m i v + K m i.rev v

lemma integral_unitExponent {u : Fin n → ℂ} (hmax : IsPhaseMax (grid n) 1 u)
    (hm : ∀ i, 0 < mass u i) (D : ℝ) (i : Fin n) :
    Integrable (unitExponent (mass u) D i) ∧
      (∫ y, unitExponent (mass u) D i y) = moment (mass u) i := by
  have hzero : unitExponent (mass u) D i (grid n i) = 0 := by
    simp [unitExponent, exponent]
  have hi := K_int hmax hm
  have hright (v : ℝ) (hv : 0 < v) :
      unitExponent (mass u) D i (grid n i + 1 * v) = K (mass u) i v := by
    rw [unitExponent, exponent_right _ _ _ _ _ zero_lt_one hv, k_one]
  have hleft (v : ℝ) (hv : 0 < v) :
      unitExponent (mass u) D i (grid n i - 1 * v) =
        (Ioi 0).indicator (K (mass u) i.rev) v := by
    rw [unitExponent, exponent_left _ _ _ _ _ zero_lt_one hv, k_one,
      indicator_of_mem (show v ∈ Ioi 0 from hv)]
  obtain ⟨he, hv⟩ := split_integral measurableSet_Ioi (Subset.refl (Ioi 0)) zero_lt_one
    hzero (hi i) (hi i.rev) hright hleft
  refine ⟨he, ?_⟩
  rw [hv, one_mul, moment, integral_add (hi i) (hi i.rev)]

/-- The exact reserve identity used for the cancellation at the entrance. -/
theorem sum_moment {u : Fin n → ℂ} (hmax : IsPhaseMax (grid n) 1 u)
    (hm : ∀ i, 0 < mass u i) (href : ∀ i, mass u i.rev = mass u i) :
    ∑ i, moment (mass u) i = 2 * Real.pi * (∑ i, u i).re := by
  have he : (fun y => ∑ i, unitExponent (mass u) 0 i y) =ᵐ[volume]
      (fun y => Real.log (1 + density (grid n) (mass u) y)) := by
    filter_upwards [exact_visits hm href 0] with y hy using hy.1
  have h := integral_congr_ae he
  rw [integral_finset_sum _ (fun i _ => (integral_unitExponent hmax hm 0 i).1),
    (reserve_integral hmax).2] at h
  simp_rw [(fun i => (integral_unitExponent hmax hm 0 i).2)] at h
  exact h

end WeightedHilbert.Regular
