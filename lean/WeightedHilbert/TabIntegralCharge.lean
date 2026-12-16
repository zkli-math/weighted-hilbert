import WeightedHilbert.BoxFast
import WeightedHilbert.TabIntegralExponential

/-! The charge is bounded by the rounded dot product of the stopping weights
and a one-sided estimate of each stopping logarithm. -/
noncomputable section
open MeasureTheory Set Real
namespace WeightedHilbert.Tab.IntCheck
open Stopping

lemma val_le_point (z : ℤ) : Box.val z ≤ point (ceilDiv z.toNat (2^30)) N := by
  have hv := Box.val_mono.monotone (Int.self_le_toNat z)
  refine hv.trans ?_
  apply point_ceil _ N_pos (by decide)
  unfold Box.val Box.S N
  push_cast
  ring

lemma costUpper_bound {x : ℕ} (hx : 0 < x) : F (height x) ≤ point (costUpper x) N := by
  have he := E_pos
  have hz := expUpper_lt x
  have h₁ : 0 < E - expUpper x := Nat.sub_pos_of_lt hz
  have h₂ := (Box.contains_fastLog E (E - expUpper x : ℕ) (by positivity) (by omega)).2
  have h₃ : exp (-height x) ≤ (expUpper x:ℝ)/E := expUpper_bound hx
  have h₄ : 0 < 1-(expUpper x:ℝ)/E := by
    rw [sub_pos, div_lt_iff₀ (by positivity), one_mul]
    exact_mod_cast hz
  have h₅ := log_le_log h₄ (sub_le_sub_left h₃ 1)
  apply le_trans _ (h₂.trans (val_le_point _))
  rw [F, Int.cast_natCast, Int.cast_natCast, Nat.cast_sub hz.le]
  apply (neg_le_neg h₅).trans
  rw [← log_inv]
  have hm : 0 < (E:ℝ) - expUpper x := sub_pos.mpr (by exact_mod_cast hz)
  apply le_of_eq
  congr 1
  field_simp

variable {l : ℕ} {es hs : List ℕ}

lemma cost_sum_bound (hl : 0 < l) (hm : meshOK l es = true) (hh : heightsOK es hs = true) :
    sumA l es hs ≤ point
      ((onMesh (fun u v => ceilDiv (N*V*(v-u)) (u*v)) l es).zipWith
        (fun w h => w * costUpper h) hs).sum (N*N) := by
  induction es generalizing hs l with
  | nil => simp [sumA, stepSum, onMesh, point_zero]
  | cons r es ih =>
    cases hs with
    | nil => simp [heightsOK] at hh
    | cons h hs =>
      obtain ⟨hlr,hm'⟩ := mesh_cons.mp hm
      obtain ⟨h₀,hh'⟩ := heights_cons.mp hh
      have ht := ih (hl.trans hlr) hm' hh'
      unfold sumA at *
      rw [stepSum, onMesh, List.zipWith_cons_cons, List.sum_cons, ← point_add, ← point_mul]
      apply add_le_add _ ht
      rw [mul_comm]
      exact mul_le_mul (weight_bound hl hlr) (costUpper_bound h₀)
        (F_pos (height_pos h₀)).le (point_nonneg _ _)

lemma valid.a_le (h : valid es hs) :
    charge (profile es hs) ≤ point (aUpper es hs) U := by
  have h₀ := cost_sum_bound start_pos h.1 h.2
  apply h.charge_le.trans
  apply (add_le_add_left h₀ _).trans
  unfold aUpper chargeUnits weights
  have hn := N_pos
  apply point_ceil _ U_pos (by positivity)
  unfold point
  push_cast
  field_simp

lemma valid.a_int_le (h : valid es hs) :
    charge (profile es hs) ≤ (↑(aUpper es hs:ℤ):ℝ)/10^13 := by
  simpa only [point,U,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat] using h.a_le

end WeightedHilbert.Tab.IntCheck
