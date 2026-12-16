import WeightedHilbert.BearingScalarProfile
import WeightedHilbert.RegularEntranceTail

/-!
# Profiles with the site at the origin

The stopping and passing profiles are the same on every rescaled row.
The constants needed below are uniform because there are only two
lengths and finitely many positions on each row.
-/
noncomputable section
open Set MeasureTheory Filter
namespace WeightedHilbert.Bearing.Mixed
open Mixture
variable {k : ℕ} {a μ L : ℝ} {A : Row k} {t : ℝ}

def visit (a : ℝ) (i : Fin k) (t : ℝ) : ℝ :=
  if 0 < t then Regular.K (mass (vector k a)) i t
  else if t < 0 then Regular.K (mass (vector k a)) i.rev (-t) else 0

lemma visit_neg (a : ℝ) (i : Fin k) (t : ℝ) : visit a i (-t) = visit a i.rev t := by
  unfold visit
  simp only [neg_neg,neg_pos,neg_neg_iff_pos,Fin.rev_rev]
  split_ifs <;> first | rfl | linarith

lemma center (hA : Sound A) (a : ℝ) (i : Fin k) (z : ℝ) :
    A.expn a i z = visit a i ((z - A.x i)/A.h) := by
  simp only [Row.expn,Stopping.exponent,Regular.k_one,visit,div_pos_iff_of_pos_right hA.hp,
    div_lt_iff₀ hA.hp,zero_mul,sub_pos,sub_neg,← neg_div,neg_sub]

lemma center_grid (a : ℝ) (i : Fin k) (z : ℝ) :
    Regular.unitExponent (mass (vector k a)) 0 i (grid k i + z) = visit a i z := by
  simp only [Regular.unitExponent,Stopping.exponent,Regular.k_one,visit,lt_add_iff_pos_right,
    show grid k i + z < grid k i ↔ z < 0 by constructor <;> intro h <;> linarith,add_sub_cancel_left,div_one,sub_add_cancel_left]

lemma visit_int (hc : Crossing a μ) (hk : k = 42 ∨ k = 43) (i : Fin k) :
    Integrable (visit a i) := by
  have hi := (Regular.integral_unitExponent (profile_max hc hk)
    (profile_pos hc hk) 0 i).1.comp_add_left (grid k i)
  simpa only [center_grid] using hi

lemma stop_int (hc : Crossing a μ) (hk : k = 42 ∨ k = 43) (i : Fin k) :
    Integrable (fun t => Stopping.F (visit a i t)/t^2) := by
  have hi := Regular.A_int (profile_max hc hk) (profile_pos hc hk)
  refine (Stopping.split_integral (f := fun t => Stopping.F (visit a i t)/t^2)
    (z := 0) (b := 1) measurableSet_Ioi (Subset.refl (Ioi 0)) zero_lt_one (by simp)
    (hi i) (hi i.rev) ?_ ?_).1
  · intro v hv; simp [visit,hv]
  · intro v hv
    simp only [zero_sub,one_mul,visit_neg,neg_sq,indicator_of_mem (mem_Ioi.mpr hv)]
    rw [visit,if_pos hv]

lemma visit_bound (hc : Crossing a μ) (hk : k = 42 ∨ k = 43) (i : Fin k) (t : ℝ) :
    0 ≤ visit a i t ∧ visit a i t ≤ 7 / t^2 := by
  have hp (j : Fin k) (u : ℝ) (hu : 0 < u) :
      0 ≤ Regular.K (mass (vector k a)) j u ∧
      Regular.K (mass (vector k a)) j u ≤ 7/u^2 :=
    ⟨(Regular.K_pos (profile_pos hc hk) j hu).le,
      (RegularEntrance.tailK (profile_pos hc hk) j hu).2.2.trans
        (div_le_div_of_nonneg_right (profile_bounds hc hk j).2 (sq_nonneg _))⟩
  rcases lt_trichotomy t 0 with h|h|h
  · simpa [visit,h,h.not_gt] using hp i.rev (-t) (by linarith)
  · simp [visit,h]
  · simpa [visit,h] using hp i t h

lemma stop_bound_aux (ht : (1:ℝ)/200 ≤ t) : |Stopping.F t| ≤ 200 := by
  have ht' : 0 < t := by linarith
  have he : (1:ℝ)/201 ≤ 1-Real.exp (-t) := by
    rw [Real.exp_neg]
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 201/200)
      (show 201/200 ≤ Real.exp t by linarith [Real.add_one_le_exp t])
    rw [one_div (Real.exp t)] at h
    linarith
  have hl : Real.log (1-Real.exp (-t)) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-t)])
  have hl' := Real.one_sub_inv_le_log_of_pos (show 0 < 1-Real.exp (-t) by linarith)
  have hu := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/201) he
  rw [one_div (1-Real.exp (-t))] at hu
  rw [Stopping.F,abs_of_nonneg (neg_nonneg.mpr hl)]
  linarith

lemma stop_bound (hc : Crossing a μ) (hk : k = 42 ∨ k = 43) (i : Fin k)
    (ht : t ∈ Icc (1/2:ℝ) 1) : |Stopping.F (visit a i t)| ≤ 200 := by
  have hv : 0 < t := by linarith [ht.1]
  have hm : (∑ i, mass (vector k a) i) ≤ 301 := by
    apply le_trans (Finset.sum_le_sum (fun j _ => (profile_bounds hc hk j).2))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rcases hk with rfl|rfl <;> norm_num
  apply stop_bound_aux
  rw [visit,if_pos hv]
  apply le_trans _ (RegularEntrance.tailK (profile_pos hc hk) i hv).2.1
  rw [le_div_iff₀ (by have h := RegularEntrance.mass_sum_pos (profile_pos hc hk) i; positivity)]
  linarith [pow_le_pow_left₀ hv.le ht.2 2,(profile_bounds hc hk i).1]

lemma expn_int (hc : Crossing a μ) (hA : Sound A) (i : Fin k) :
    Integrable (A.expn a i) := by
  rw [show A.expn a i = _ from funext (center hA a i)]
  exact ((visit_int hc hA.active i).comp_div hA.hp.ne').comp_sub_right _

lemma expn_bound (hc : Crossing a μ) (hA : Sound A) (i : Fin k) (z : ℝ) :
    0 ≤ A.expn a i z ∧ A.expn a i z ≤ 7*A.h^2 / (z-A.x i)^2 := by
  rw [center hA]
  refine ⟨(visit_bound hc hA.active i _).1,(visit_bound hc hA.active i _).2.trans_eq ?_⟩
  rw [div_pow,div_div_eq_mul_div]


structure Control (f : ℝ → ℝ) (L : ℝ) : Prop where
  one : 1 ≤ L
  pass_int : Integrable f
  stop_int : Integrable (fun t => Stopping.F (f t)/t^2)
  pass_cost : (∫ t, |f t|) ≤ L
  stop_cost : (∫ t, |Stopping.F (f t)/t^2|) ≤ L
  pass_pt : ∀ t, |f t| ≤ 7/t^2
  stop_pt : ∀ t ∈ Icc (1/2:ℝ) 1, |Stopping.F (f t)| ≤ 200

private def budget (k : ℕ) (a : ℝ) : ℝ :=
  ∑ i : Fin k, ((∫ t, |visit a i t|) + ∫ t, |Stopping.F (visit a i t)/t^2|)

private lemma budget_nn (k : ℕ) (a : ℝ) : 0 ≤ budget k a := by
  refine Finset.sum_nonneg (fun i _ => add_nonneg ?_ ?_)
  · exact integral_nonneg fun _ => abs_nonneg _
  · exact integral_nonneg fun _ => abs_nonneg _

lemma controls (hc : Crossing a μ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {k : ℕ}, k = 42 ∨ k = 43 → ∀ i : Fin k, Control (visit a i) L := by
  let L := 1 + budget 42 a + budget 43 a
  have hl : 1 ≤ L := by unfold L;linarith [budget_nn 42 a,budget_nn 43 a]
  refine ⟨L,hl,?_⟩
  intro k hk i
  have hb : budget k a ≤ L := by
    unfold L
    rcases hk with rfl|rfl <;> linarith [budget_nn 42 a,budget_nn 43 a]
  have hs : (∫ t, |visit a i t|) + (∫ t, |Stopping.F (visit a i t)/t^2|) ≤ L := by
    apply le_trans _ hb
    unfold budget
    apply Finset.single_le_sum _ (Finset.mem_univ i)
    exact fun j _ => add_nonneg (integral_nonneg fun _ => abs_nonneg _)
      (integral_nonneg fun _ => abs_nonneg _)
  exact {
    one := hl
    pass_int := visit_int hc hk i
    stop_int := stop_int hc hk i
    pass_cost := le_trans (le_add_of_nonneg_right (integral_nonneg fun _ => abs_nonneg _)) hs
    stop_cost := le_trans (le_add_of_nonneg_left (integral_nonneg fun _ => abs_nonneg _)) hs
    pass_pt := fun t => (abs_of_nonneg (visit_bound hc hk i t).1).trans_le (visit_bound hc hk i t).2
    stop_pt := fun _ ht => stop_bound hc hk i ht
  }

end WeightedHilbert.Bearing.Mixed
