import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import WeightedHilbert.BoxReal

/-!
# A short certified logarithm

Reduce to an argument in [1,2] and put u = (x-1)/(x+1). The first
forty odd powers give the logarithm to within one unit of the fixed
scale, since 0 ≤ u ≤ 1/3. All intermediate rounding is outward.
-/

noncomputable section
open Finset

namespace WeightedHilbert.Box

private def poly (r : ℝ) (n k : ℕ) : ℝ :=
  ∑ j ∈ range n, 1/((k:ℝ) + 2*j) * r^j

private theorem poly_succ (r : ℝ) (n k : ℕ) :
    poly r (n+1) k = 1/(k:ℝ) + r * poly r n (k+2) := by
  rw [poly,sum_range_succ',poly,Finset.mul_sum,add_comm]
  norm_num
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ,show (k:ℝ)+2*((i:ℝ)+1) = k+2+2*i by ring]
  ring

theorem rat_lo_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (rat a b).lo :=
  Int.ediv_nonneg (mul_nonneg ha S_pos.le) hb

theorem pmul_lo_nonneg {A B : Box} (hA : 0 ≤ A.lo) (hB : 0 ≤ B.lo) :
    0 ≤ (A.pmul B).lo :=
  Int.ediv_nonneg (mul_nonneg hA hB) S_pos.le

private theorem series_spec {r : ℝ} {T : Box} (ht : T.Contains r)
    (ht' : 0 ≤ T.lo) (n k : ℕ) (hk : 0 < k) :
    (series T n k).Contains (poly r n k) ∧ 0 ≤ (series T n k).lo := by
  induction n generalizing k with
  | zero =>
    rw [series,poly,Finset.range_zero,Finset.sum_empty]
    exact ⟨contains_zero,by change 0 ≤ (0:ℤ)*S; simp⟩
  | succ n ih =>
    rw [series,poly_succ]
    have hpos : 0 < (k:ℤ) := by exact_mod_cast hk
    obtain ⟨ih₁,ih₂⟩ := ih (k+2) (by omega)
    have hq : (rat 1 k).Contains (1/(k:ℝ)) := by
      simpa only [Int.cast_one,Int.cast_natCast] using contains_rat 1 k hpos
    exact ⟨hq.add (ht.pmul ih₁ ht' ih₂),
      add_nonneg (rat_lo_nonneg (by decide) hpos.le) (pmul_lo_nonneg ht' ih₂)⟩

private def term (u : ℝ) (j : ℕ) : ℝ := 2 * (1/(2*j+1)) * u^(2*j+1)

private theorem partial_sum (u : ℝ) (n : ℕ) :
    (∑ j ∈ range n, term u j) = (u+u)*poly (u*u) n 1 := by
  rw [poly,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [term, Nat.cast_one,add_comm (1:ℝ) (2*(i:ℝ)),pow_succ,pow_mul,sq]
  ring

private theorem tail_upper {u r : ℝ} (hu : 0 ≤ u) (hr : u ≤ r) (hr' : r ≤ 1/3)
    (n i : ℕ) : term u (i+n) ≤ 2 * r^(2*n+1) * (1/9:ℝ)^i := by
  have hp := hu.trans hr
  have h : 1/((2:ℝ)*((i+n:ℕ):ℝ)+1) ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by simp; positivity)
  calc
    _ ≤ 2 * 1 * r^(2*(i+n)+1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num))
        (pow_le_pow_left₀ hu hr _) (by positivity) (by norm_num)
    _ = 2*r^(2*n+1) * (r^2)^i := by
      rw [show 2*(i+n)+1 = 2*n+1+2*i by omega, pow_add, pow_mul]
      ring
    _ ≤ _ := by
      have hr₂ : r^2 ≤ 1/9 := by
        simpa only [show (1/3:ℝ)^2=1/9 by norm_num] using pow_le_pow_left₀ hp hr' 2
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr₂ _) (by positivity)

private theorem log_error {u r : ℝ} (hu : 0 ≤ u) (hr : u ≤ r) (hr' : r ≤ 1/3)
    {n : ℕ} {b : ℤ} (h : 2*r^(2*n+1)*(1-1/9)⁻¹ ≤ val b) :
    (⟨0,b⟩ : Box).Contains (Real.log (1+u) - Real.log (1-u) -
      (u+u)*poly (u*u) n 1) := by
  have hs : HasSum (term u) (Real.log (1+u)-Real.log (1-u)) :=
    Real.hasSum_log_sub_log_of_abs_lt_one (by rw [abs_of_nonneg hu]; linarith)
  have ht := hs.summable.sum_add_tsum_nat_add n
  rw [hs.tsum_eq, partial_sum] at ht
  rw [← ht, add_sub_cancel_left]
  constructor
  · change val 0 ≤ _
    rw [val_zero]
    exact tsum_nonneg fun i => by unfold term; positivity
  · have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/9)
        (by norm_num)).mul_left (2 * r^(2*n+1))
    apply (((summable_nat_add_iff n).mpr hs.summable).tsum_le_tsum
      (tail_upper hu hr hr' n) hg.summable).trans
    rw [hg.tsum_eq]
    exact h

private theorem log_identity {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : ℝ} (h : u = (a-b)/(a+b)) :
    Real.log (1+u)-Real.log (1-u) = Real.log (a/b) := by
  have h₁ : 1 + u = 2*a/(a+b) := by rw [h]; field_simp; ring
  have h₂ : 1 - u = 2*b/(a+b) := by rw [h]; field_simp; ring
  rw [h₁,h₂,← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp

theorem contains_series_log (a b : ℤ) (hb : 0 < b) (ha : b ≤ a)
    {r : ℝ} (hr : ((a:ℝ)-b)/(a+b) ≤ r) (hr' : r ≤ 1/3)
    {n : ℕ} {e : ℤ} (h : 2*r^(2*n+1)*(1-1/9)⁻¹ ≤ val e) :
    let U := rat (a-b) (a+b)
    (pmul (U+U) (series (pmul U U) n 1) + (⟨0,e⟩ : Box)).Contains (Real.log ((a:ℝ)/b)) := by
  let u : ℝ := ((a:ℝ)-b)/(a+b)
  let U := rat (a-b) (a+b)
  have hab : 0 < a+b := by omega
  have hl : 0 ≤ U.lo := rat_lo_nonneg (by omega) hab.le
  have hU : U.Contains u := by
    simpa only [Int.cast_sub,Int.cast_add] using contains_rat (a-b) (a+b) hab
  have hu := hU.nonneg hl
  have ha₀ : (0:ℝ) < a := by exact_mod_cast (lt_of_lt_of_le hb ha)
  have hb₀ : (0:ℝ) < b := by exact_mod_cast hb
  have ht := hU.pmul hU hl hl
  obtain ⟨hP,hP'⟩ := series_spec ht (pmul_lo_nonneg hl hl) n 1 (by decide)
  have had : 0 ≤ (U+U).lo := add_nonneg hl hl
  have hv := ((hU.add hU).pmul hP had hP').add (log_error hu hr hr' h)
  rw [add_sub_cancel,log_identity ha₀ hb₀ (u := u) rfl] at hv
  exact hv

set_option maxRecDepth 4000 in
theorem contains_log12 (a b : ℤ) (hb : 0 < b) (ha : b ≤ a) (ha' : a ≤ 2*b) :
    (log12 a b).Contains (Real.log ((a:ℝ)/b)) := by
  have ha₀ : (0:ℝ) < a := by exact_mod_cast (lt_of_lt_of_le hb ha)
  have hb₀ : (0:ℝ) < b := by exact_mod_cast hb
  have hr : ((a:ℝ)-b)/(a+b) ≤ 1/3 := (div_le_iff₀ (by positivity)).mpr
    (by linarith [show (a:ℝ) ≤ 2*b by exact_mod_cast ha'])
  exact contains_series_log a b hb ha hr le_rfl (n := 40) (e := 1) (by norm_num [val,S])

theorem contains_logTwo : logTwo.Contains (Real.log 2) := by
  simpa only [Int.cast_ofNat,Int.cast_one,div_one] using
    contains_log12 2 1 (by decide) (by decide) (by decide)

theorem log_normalize (a b : ℤ) (hb : 0 < b) (ha : b ≤ a) :
    let j := (a/b).toNat.log2
    b * (2:ℤ)^j ≤ a ∧ a ≤ 2*(b * (2:ℤ)^j) := by
  have h : 1 ≤ a/b := (Int.le_ediv_iff_mul_le hb).mpr (by simpa)
  have hp := Nat.log2_self_le (n := (a/b).toNat) (by omega)
  have hq := Nat.lt_log2_self (n := (a/b).toNat)
  let j := (a/b).toNat.log2
  have e : ((a/b).toNat:ℤ) = a/b := Int.toNat_of_nonneg (by omega)
  have hl : (2:ℤ)^j ≤ a/b := by
    rw [← e]
    exact_mod_cast hp
  have hr : a/b < (2:ℤ)^(j+1) := by
    rw [← e]
    exact_mod_cast hq
  constructor
  · rw [mul_comm]
    exact (Int.le_ediv_iff_mul_le hb).mp hl
  · apply ((Int.ediv_lt_iff_lt_mul hb).mp hr).le.trans_eq
    dsimp only [j]
    rw [pow_succ]
    ring

theorem contains_logUp (a b : ℤ) (hb : 0 < b) (ha : b ≤ a) :
    (logUp a b).Contains (Real.log ((a:ℝ)/b)) := by
  let j := (a/b).toNat.log2
  have h₀ : 0 < b * (2:ℤ)^j := by positivity
  obtain ⟨hl,hr⟩ := log_normalize a b hb ha
  have ht := (contains_log12 a (b*2^j) h₀ hl hr).add ((contains_nat j).mul contains_logTwo)
  have ha₀ : (0:ℝ) < a := Int.cast_pos.mpr (hb.trans_le ha)
  have hb₀ : (0:ℝ) < b := Int.cast_pos.mpr hb
  rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Real.log_div ha₀.ne' (by positivity),
    Real.log_mul hb₀.ne' (by positivity),Real.log_pow, ← sub_sub,sub_add_cancel,
    ← Real.log_div ha₀.ne' hb₀.ne'] at ht
  exact ht

theorem contains_logRatio (a b : ℤ) (ha : 0 < a) (hb : 0 < b) :
    (logRatio a b).Contains (Real.log ((a:ℝ)/b)) := by
  unfold logRatio
  split
  next h =>
    rw [← inv_div, Real.log_inv]
    exact (contains_logUp b a ha h.le).neg
  next h => exact contains_logUp a b hb (le_of_not_gt h)

set_option maxRecDepth 5000 in
theorem Contains.log {X : Box} {x : ℝ} (hx : X.Contains x) (hpos : 0 < X.lo) :
    X.log.Contains (Real.log x) := by
  have hlo := contains_logRatio X.lo S hpos S_pos
  have hhi := contains_logRatio X.hi S (hpos.trans_le hx.ordered) S_pos
  change val (logRatio X.lo S).lo ≤ Real.log x ∧ Real.log x ≤ val (logRatio X.hi S).hi
  constructor
  · exact hlo.1.trans (Real.log_le_log (val_pos.mpr hpos) hx.1)
  · exact (Real.log_le_log (hx.pos hpos) hx.2).trans hhi.2

end WeightedHilbert.Box

