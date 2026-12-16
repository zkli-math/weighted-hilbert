import Arithmetic.BoxFastData
import WeightedHilbert.BoxLog

/-!
# Proof of the shorter logarithm calculation

After dividing out the tabulated factor, the series variable is at
most 1/32768. The omitted terms contribute less than 2⁻¹⁰³.
-/

noncomputable section
namespace WeightedHilbert.Box

private theorem table_get {n : ℕ} (f : Fin n → Box) (i : ℕ) (hi : i < n) :
    (Array.ofFn f)[i]! = f ⟨i,hi⟩ := by
  rw [getElem!_pos (Array.ofFn f) i (by simpa using hi),Array.getElem_ofFn]

private theorem table_spec {p : ℤ} (hl : logScale ≤ p) (hu : p ≤ 2*logScale) :
    logTable[(p-logScale).toNat]!.Contains (Real.log ((p:ℝ)/logScale)) := by
  have hi : (p-logScale).toNat < 16385 := by unfold logScale at *; omega
  rw [logTable,table_get _ _ hi]
  dsimp only
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr hl),add_sub_cancel]
  exact contains_log12 p logScale (by decide) hl hu

private theorem correction_spec (x y : ℤ) (hy : 0 < y) (hx : y ≤ x)
    (h : 32768*(x-y) ≤ x+y) :
    (correction x y).Contains (Real.log ((x:ℝ)/y)) := by
  have hx₀ : (0:ℝ) < x := by exact_mod_cast hy.trans_le hx
  have hy₀ : (0:ℝ) < y := by exact_mod_cast hy
  have hh : ((x:ℝ)-y)/(x+y) ≤ 1/32768 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 32768*((x:ℝ)-y) ≤ x+y := by exact_mod_cast h
    linarith
  exact contains_series_log x y hy hx hh (by norm_num) (n := 3) (e := 131072)
    (by norm_num [val,S])

private theorem mantissa_spec (a b : ℤ) (hb : 0 < b) (ha : b ≤ a) (ha' : a ≤ 2*b) :
    (logMantissa a b).Contains (Real.log ((a:ℝ)/b)) := by
  let p := a*logScale/b
  have hl : logScale ≤ p := (Int.le_ediv_iff_mul_le hb).mpr (by unfold logScale; omega)
  have hu : p ≤ 2*logScale := by
    have he : p < 2*logScale+1 :=
      (Int.ediv_lt_iff_lt_mul hb).mpr (by unfold logScale; omega)
    omega
  have hp : 0 < p := (show 0 < logScale by decide).trans_le hl
  have hd := (Int.le_ediv_iff_mul_le hb).mp (le_refl p)
  have he := (Int.ediv_lt_iff_lt_mul hb).mp (lt_add_one p)
  have hs : 32768*(a*logScale-p*b) ≤ a*logScale+p*b := by
    have := mul_le_mul_of_nonneg_right hl hb.le
    rw [add_mul,one_mul] at he
    unfold logScale at *
    omega
  have h := (correction_spec (a*logScale) (p*b) (by positivity) hd hs).add
    (table_spec hl hu)
  have h₁ : (0:ℝ) < a := by exact_mod_cast hb.trans_le ha
  have h₂ : (0:ℝ) < b := by exact_mod_cast hb
  have h₃ : (0:ℝ) < p := by exact_mod_cast hp
  have h₄ : (0:ℝ) < logScale := by norm_num [logScale]
  rw [Int.cast_mul,Int.cast_mul,← Real.log_mul (by positivity) (by positivity),
    show ((a:ℝ)*logScale/(p*b))*(p/logScale) = a/b by field_simp] at h
  exact h

theorem contains_fastLog (a b : ℤ) (hb : 0 < b) (ha : b ≤ a) :
    (fastLog a b).Contains (Real.log ((a:ℝ)/b)) := by
  let j := (a/b).toNat.log2
  have h₀ : 0 < b * (2:ℤ)^j := by positivity
  obtain ⟨hl,hr⟩ := log_normalize a b hb ha
  have ht := (mantissa_spec a (b*2^j) h₀ hl hr).add ((contains_nat j).mul contains_logTwo)
  have ha₀ : (0:ℝ) < a := Int.cast_pos.mpr (hb.trans_le ha)
  have hb₀ : (0:ℝ) < b := Int.cast_pos.mpr hb
  rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Real.log_div ha₀.ne' (by positivity),
    Real.log_mul hb₀.ne' (by positivity),Real.log_pow, ← sub_sub,sub_add_cancel,
    ← Real.log_div ha₀.ne' hb₀.ne'] at ht
  exact ht

theorem contains_shortRatio (a b : ℤ) (ha : 0 < a) (hb : 0 < b) :
    (shortRatio a b).Contains (Real.log ((a:ℝ)/b)) := by
  unfold shortRatio
  split
  next h =>
    rw [← inv_div, Real.log_inv]
    exact (contains_fastLog b a ha h.le).neg
  next h => exact contains_fastLog a b hb (le_of_not_gt h)

set_option maxRecDepth 5000 in
theorem Contains.shortLog {X : Box} {x : ℝ} (hx : X.Contains x) (hpos : 0 < X.lo) :
    X.shortLog.Contains (Real.log x) := by
  have hlo := contains_shortRatio X.lo S hpos S_pos
  have hhi := contains_shortRatio X.hi S (hpos.trans_le hx.ordered) S_pos
  change val (shortRatio X.lo S).lo ≤ Real.log x ∧ Real.log x ≤ val (shortRatio X.hi S).hi
  constructor
  · exact hlo.1.trans (Real.log_le_log (val_pos.mpr hpos) hx.1)
  · exact (Real.log_le_log (hx.pos hpos) hx.2).trans hhi.2

end WeightedHilbert.Box

