import WeightedHilbert.RateTravelPrice

/-!
# Accumulation of the entrance savings

A nonzero d i on the right or e i on the left contributes at the receiving
site. Keeping the extra term in every suffix retains the sum of all such
contributions for a fixed starting site, even when many strings intervene.
-/
noncomputable section
open MeasureTheory
namespace WeightedHilbert.RateTravel
open Stopping

variable {n : ℕ} {x b p q d e : Fin n → ℝ} {r l : Fin n → Ray} {c : ℝ}

def Extra (p q : Fin n → ℝ) (r l : Fin n → Ray) (d : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, i.val + 1 = j.val →
    First (r i) (raise (r j) (d j)) (l j) (p i) (q j) ∧
    Tail (r i) (raise (r j) (d j)) (l j) (p i) (q j)

def Both (p q : Fin n → ℝ) (r l : Fin n → Ray) (d e : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, i.val + 1 = j.val →
    First (r i) (raise (r j) (d j)) (l j) (p i) (q j) ∧
    Tail (r i) (raise (r j) (d j)) (l j) (p i) (q j) ∧
    First (l j) (raise (l i) (e i)) (r i) (q j) (p i) ∧
    Tail (l j) (raise (l i) (e i)) (r i) (q j) (p i)

def toll (x b d : Fin n → ℝ) (j i : Fin n) :=
  d i * b i ^ 3 / (x i - x j)^4

def cost (x b d e : Fin n → ℝ) (j i : Fin n) :=
  (if j < i then d i else if i < j then e i else 0) * b i ^ 3 / |x i - x j|^4

theorem suffix_extra (hx : StrictMono x) (hb : Admissible x b)
    (ht : Tests x b c r l p q) (he : Extra p q r l d) (j i : Fin n) (hji : j < i) :
    (x i - x j) * (suffix (spatial x b r l p q j) i.val + suffix (toll x b d j) i.val) ≤
      B (raise (r i) (d i)) (l i) (b i / (x i - x j)) (q i) := by
  have hd := sub_pos.mpr (hx hji)
  have hbd : b i ≤ x i - x j := by
    simpa only [abs_of_pos hd] using hb.sep i j hji.ne'
  have hy := div_pos (hb.pos i) hd
  have hcost : (x i - x j) * toll x b d j i = d i * (b i / (x i - x j))^3 := by
    unfold toll
    field_simp
  rw [raise_B _ _ _ _ hy, suffix_step, suffix_step (toll x b d j), ← hcost]
  rw [show ∀ a t u v : ℝ, a+t+(u+v) = (a+(t+v))+u by intros; ring,
    mul_add, add_le_add_iff_right, mul_add, spatial, mul_div_cancel₀ _ hd.ne']
  apply passing_add (ht.goodR i) hy
  by_cases h : i.val+1 < n
  · let t : Fin n := ⟨i.val+1,h⟩
    have hit : i < t := Nat.lt_succ_self _
    obtain ⟨hp,hq,_⟩ := ht.next i t rfl
    have hG := sub_pos.mpr (hx hit)
    apply rescale_tail (he i t rfl).2 hd hG (hb.pos i) hbd hp hq
    rw [show x i - x j + (x t - x i) = x t - x j by ring]
    exact suffix_extra hx hb ht he j t (hji.trans hit)
  · rw [show i.val+1=n by omega, suffix_end, suffix_end, add_zero, mul_zero]
    exact saving_nonneg (ht.goodR i) hy
termination_by n - i.val
decreasing_by omega

theorem right_extra (hx : StrictMono x) (hb : Admissible x b)
    (ht : Tests x b c r l p q) (he : Extra p q r l d) (j : Fin n) :
    A (r j) (p j) + b j * (rightSum x b r l p q j + suffix (toll x b d j) (j.val+1)) ≤
      (r j).T := by
  rw [rightSum_suffix]
  by_cases h : j.val+1 < n
  · let t : Fin n := ⟨j.val+1,h⟩
    have hjt : j < t := Nat.lt_succ_self _
    obtain ⟨hp,hq,_⟩ := ht.next j t rfl
    have hnext := suffix_extra hx hb ht he j t hjt
    rw [← hq] at hnext
    have hmul := mul_le_mul_of_nonneg_left hnext (ht.goodR j).ratio.1.le
    rw [← mul_assoc, show p j * (x t - x j) = b j by
      rw [hp, div_mul_cancel₀ _ (sub_pos.mpr (hx hjt)).ne']] at hmul
    exact le_trans (add_le_add_left hmul _) (he j t rfl).1
  · have hend : j.val+1=n := by omega
    obtain ⟨hp,h₀⟩ := ht.rightEnd j hend
    rw [hend, suffix_end, suffix_end, add_zero, mul_zero, add_zero, hp]
    exact h₀

theorem cost_split (hx : StrictMono x) (b d e : Fin n → ℝ) (j : Fin n) :
    ∑ i, cost x b d e j i = suffix (toll x b d j) (j.val+1) +
      suffix (toll (fun i => -x i.rev) (fun i => b i.rev) (fun i => e i.rev) j.rev)
        (j.rev.val+1) := by
  unfold suffix
  rw [← Equiv.sum_comp Fin.revPerm (fun i =>
    if j.rev.val+1 ≤ i.val then
      toll (fun i => -x i.rev) (fun i => b i.rev) (fun i => e i.rev) j.rev i else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change cost x b d e j i = _ + if j.rev.val+1 ≤ i.rev.val then
    toll (fun i => -x i.rev) (fun i => b i.rev) (fun i => e i.rev) j.rev i.rev else 0
  rw [cost,toll,toll,Fin.rev_rev,Fin.rev_rev,neg_sub_neg,Fin.val_rev,Fin.val_rev]
  rcases lt_trichotomy j i with h|h|h
  · rw [if_pos h,if_pos (by omega : j.val+1 ≤ i.val), if_neg (by omega),
      add_zero,abs_of_pos (sub_pos.mpr (hx h))]
  · subst i
    simp
  · rw [if_neg (not_lt.mpr h.le),if_pos h,if_neg (by omega : ¬j.val+1 ≤ i.val),
      if_pos (by omega), zero_add,abs_sub_comm,abs_of_pos (sub_pos.mpr (hx h))]

theorem site_extra (hx : StrictMono x) (hb : Admissible x b)
    (ht : Tests x b c r l p q) (he : Both p q r l d e) (j : Fin n) :
    b j * ((∫ y, siteCharge x b r l p q j y / (y - x j)^2) + ∑ i, cost x b d e j i) ≤
      (r j).T + (l j).T := by
  have hR := right_extra hx hb ht (d := d) (fun i k h => ⟨(he i k h).1,(he i k h).2.1⟩) j
  have hL := right_extra (strictMono_reflect hx) (admissible_reflect hb) ht.reflect
    (d := fun i => e i.rev)
    (fun i k h => (he k.rev i.rev (by rw [Fin.val_rev,Fin.val_rev]; omega)).2.2) j.rev
  simp only [Fin.rev_rev] at hL
  rw [(cost_integral hx hb.pos ht.goodR ht.goodL j).2,cost_split hx,mul_add,mul_add,mul_add,
    mul_div_cancel₀ _ (hb.pos j).ne']
  linarith only [hR,hL]

/-- The ray tests with the extra receiving prices retain every saving
after summing the entropy estimate. -/
theorem energy_extra (hx : StrictMono x) (hb : Admissible x b)
    (ht : Tests x b c r l p q) (he : Both p q r l d e)
    {m : Fin n → ℝ} (hm : ∀ i, 0 ≤ m i) (hE : Integrable (entropy x m 0)) :
    (∑ j, m j * ∑ i, cost x b d e j i) ≤ 2 * Real.pi * (c * weight b m - energy x m 0) := by
  have hC := site_subprobability hx hb.pos ht.goodR ht.goodL
  have hI := fun j => (cost_integral hx hb.pos ht.goodR ht.goodL j).1
  rw [mul_sub,le_sub_iff_add_le',weight]
  refine (add_le_add_right (schur x m hm (siteCharge x b r l p q) hE hC hI) _).trans ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj := (site_extra hx hb ht he j).trans (ht.budget j)
  rw [mul_comm (b j)] at hj
  have hc := (le_div_iff₀ (hb.pos j)).mpr hj
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hc (hm j)) ?_) <;> exact le_of_eq (by ring)

end WeightedHilbert.RateTravel
