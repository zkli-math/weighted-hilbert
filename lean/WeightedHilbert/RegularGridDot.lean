import WeightedHilbert.RegularGridCut
import Arithmetic.RegularGridDotData

/-!
# Enclosing complete integrals by cached scalar products

All rows and all kernels are checked at their own precision before the dot
product. The error for the discarded infinite tail is added afterwards.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators
namespace WeightedHilbert.RegularGrid

open Stopping Regular

open Box (Triple)
open RegularMoment (point point_nonneg point_lt)

variable {n : ℕ} {m : Fin n → ℝ} {i : Fin n}
variable {A R : Prepared} {bm : Array Box} {l r : ℚ} {y : ℝ}

structure Certified (m : Fin n → ℝ) (i : Fin n) (A : Prepared) : Prop where
  ok : A.ok = true
  data : ∃ f : ℕ → Triple, A = prepare f ∧ ∀ k < 608, Moment m i k (f k)

lemma cache_certified (hn : n ≤ 55) (hm : ∀ i, 0 < m i)
    (hb : ∀ j : Fin n, bm[j.val]!.Contains (m j)) (ho : rowsOK n bm = true)
    (hv : allValid (cache (rows n bm)) = true) (i : Fin n) :
    Certified m i (cache (rows n bm))[i.val]! := by
  rw [cache_rows_get]
  exact ⟨cache_rows_ok hv i, momentVec n bm i.val, rfl, moment_ok hn hm hb ho i⟩

lemma Certified.dot {p : ℕ → ℝ} {g : ℕ → Triple}
    (hA : Certified m i A) (hg : (prepare g).ok = true)
    (h : ∀ k < 608, ∀ B : Triple, B.valid = true → Moment m i k B →
       (pairValue (g k) B).Contains (p k)) :
    (product (prepare g) A).Contains (∑ k ∈ Finset.range 608, p k) := by
  obtain ⟨ha,f,rfl,hf⟩ := hA
  exact product_contains hg ha (fun k hk => h k hk _ (vec_valid ha hk) (hf k hk))

def shiftSum (m : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k ∈ Finset.range 608, momentCell m i k

lemma shift_contains (hA : Certified m i A) (hu : unitShift.ok = true) :
    (shift A).Contains (shiftSum m i) := by
  apply hA.dot (g := shiftVec) hu
  intro k hk B hv hB
  have ht := uniform_pair hv hB Box.contains_one
  rw [one_mul] at ht
  exact ht

lemma save_contains (hA : Certified m i A) {back : Bool}
    (hs : (prepare (saveVec back l r)).ok = true) :
    (saved (prepare (saveVec back l r)) A).Contains
      (reduceSum m i (fun k => (saveQ back l r k:ℝ))) := by
  have hx : (boxQ (5/2)).Contains (5/2) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using contains_boxQ (5/2)
  apply hx.mul
  exact hA.dot hs (fun k _ _ hv hB => uniform_pair hv hB (contains_boxQ _))

lemma outward_contains (hm : ∀ i, 0 < m i) (hi : IntegrableOn (K m i) (Ioi 0))
    (hA : Certified m i A) {der : Bool} (hf : (prepare (outwardVec der l r)).ok = true)
    (hl : 0 ≤ l) (hy : y ∈ Icc (l:ℝ) r) :
    (product (prepare (outwardVec der l r)) A).Contains
      ((∑ k ∈ Finset.range 608, whole der m i y k) +
        (if der then 1 else 0) * shiftSum m i) := by
  rw [shiftSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact hA.dot hf (fun _ hk _ hv hB => outward_pair hm hi hk hv hB der hl hy)

lemma inward_contains (hm : ∀ i, 0 < m i) (hi : IntegrableOn (K m i) (Ioi 0))
    (hA : Certified m i A) {der : Bool} (hf : (prepare (inwardVec der l r)).ok = true)
    (hl : 0 ≤ l) (hy : 0 < y) (hyr : y ∈ Icc (l:ℝ) r)
    (hcut : vGrid.all (cutOK l r) = true) :
    (product (prepare (inwardVec der l r)) A).Contains
      (∑ k ∈ Finset.range 608, inward der m i y k) := by
  exact hA.dot hf (fun k hk _ hv hB => inward_pair hm hi hk hv hB der hl hy hyr
    (all_range (k := 608) hcut k hk))

lemma cancel_shift {F B A R : Prepared} {s : Box} {a b t : ℝ} {der : Bool}
    (hf : (product F A).Contains (a + (if der then 1 else 0) * t))
    (hb : (product B R).Contains b) (hs : s.Contains t) :
    (truncated der F B A R s).Contains (a+b) := by
  cases der
  · simp only [Bool.false_eq_true, if_false, zero_mul, add_zero] at hf
    exact hf.add hb
  · simp only [if_true, one_mul] at hf
    have hh := (hf.add hb).sub hs
    rw [show (a+t+b)-t = a+b by ring] at hh
    exact hh

lemma tail_error {M : Box} (hM : M.Contains (m i)) (hm : ∀ i, 0 < m i)
    (href : ∀ i, m i.rev = m i) (hi : ∀ i, IntegrableOn (K m i) (Ioi 0))
    (der : Bool) (hy : 0 < y) :
    (boxQ (tailQ der) * M).err.Contains
      (total der m i y - ((∑ k ∈ Finset.range 608, whole der m i y k) +
        ∑ k ∈ Finset.range 608, inward der m i.rev y k)) := by
  apply ((contains_boxQ _).mul hM).err_of_abs
  refine (total_tail hm href hi der i hy).trans (le_trans ?_ (le_abs_self _))
  cases der <;> simp only [tailQ, tailFactor, if_true, Bool.false_eq_true, if_false,
    Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] <;> exact le_of_eq (by ring)

lemma boundTotal_contains (hm : ∀ i, 0 < m i) (href : ∀ i, m i.rev = m i)
    (hi : ∀ i, IntegrableOn (K m i) (Ioi 0)) (hA : Certified m i A)
    (hR : Certified m i.rev R) {M s : Box} (hM : M.Contains (m i))
    (hs : s.Contains (shiftSum m i)) {der : Bool}
    (hf : (prepare (outwardVec der l r)).ok = true)
    (hb : (prepare (inwardVec der l r)).ok = true)
    (hl : 0 ≤ l) (hy : 0 < y) (hyr : y ∈ Icc (l:ℝ) r)
    (hcut : vGrid.all (cutOK l r) = true) :
    (boundTotal der (prepare (outwardVec der l r)) (prepare (inwardVec der l r)) A R s M).Contains
      (total der m i y) := by
  have ht := cancel_shift (der := der) (outward_contains hm (hi i) hA hf hl hyr)
    (inward_contains hm (hi _) hR hb hl hy hyr hcut) hs
  have he := ht.add (tail_error hM hm href hi der hy)
  rw [add_sub_cancel] at he
  exact he

end WeightedHilbert.RegularGrid
