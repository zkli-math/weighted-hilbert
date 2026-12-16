import WeightedHilbert.RegularMomentRanges

/-!
# Fixed-point bounds for the exact primitives and the smooth polynomial

The formulas avoid evaluation of log at the zero endpoint. The test of
the combined estimate includes the test of the second derivative range.
-/
noncomputable section
namespace WeightedHilbert.RegularMoment
open Checked Set

theorem edgeBox_contains (k : ℕ) : (edgeBox k).Contains (point k) := by
  have h := Box.contains_rat (edge k) 32 (by decide)
  norm_num only [Int.cast_natCast, Int.cast_ofNat] at h
  exact h

theorem centerBox_contains (k : ℕ) :
    (centerBox k).Contains (center (point k) (point (k+1))) := by
  have h := Box.contains_rat ((edge k : ℤ) + edge (k+1)) 64 (by decide)
  convert h using 1
  unfold center point
  push_cast
  ring

theorem halfBox_contains (k : ℕ) :
    (halfBox k).Contains (half (point k) (point (k+1))) := by
  have h := Box.contains_rat ((edge (k+1) : ℤ) - edge k) 64 (by decide)
  convert h using 1
  unfold half point
  push_cast
  ring

theorem spanBox_contains {k : ℕ} {v : ℝ} (hv : v ∈ Ioo (point k) (point (k+1))) :
    (spanBox k).Contains v :=
  ⟨((edgeBox_contains k).hull_left (edgeBox (k+1))).1.trans hv.1.le,
    hv.2.le.trans ((edgeBox_contains (k+1)).hull_right (edgeBox k)).2⟩

theorem zeroCalc_sound (k : ℕ) : (zeroCalc k).Sound (logZero (point k)) := by
  unfold zeroCalc
  split
  · next h =>
      rw [show point k = 0 by simp [point, h], show logZero 0 = 0 by simp [logZero]]
      exact sound_zero
  · have hv := of_contains (edgeBox_contains k)
    exact (sound_two.mul hv).mul (sound_one.sub hv.log)

theorem linearCalc_sound (k : ℕ) : (linearCalc k).Sound (logFirst (point k)) := by
  unfold linearCalc
  split
  · next h =>
      rw [show point k = 0 by simp [point, h], show logFirst 0 = 0 by simp [logFirst]]
      exact sound_zero
  · have hv := of_contains (edgeBox_contains k)
    exact (hv.pow 2).mul ((sound_one.div sound_two).sub hv.log)

theorem singularCalc_sound (small dest : Bool) (k : ℕ) :
    (singularCalc small dest k).Sound (singularMoment small dest (point k) (point (k+1))) := by
  cases small
  · exact sound_zero
  · have hl := of_contains (edgeBox_contains k)
    have hr := of_contains (edgeBox_contains (k+1))
    have hu := (zeroCalc_sound (k+1)).sub (zeroCalc_sound k)
    have hv := (linearCalc_sound (k+1)).sub (linearCalc_sound k)
    cases dest
    · exact ((hr.mul hu).sub hv).div (hr.sub hl)
    · exact (hv.sub (hl.mul hu)).div (hr.sub hl)

theorem orientCalc_sound (dest : Bool) : (orientCalc dest).Sound (orient dest) := by
  cases dest
  · exact sound_one.neg
  · exact sound_one

theorem smoothMomentCalc_sound (dest : Bool) (k : ℕ) {U D B : Checked} {u d b : ℝ}
    (hu : U.Sound u) (hd : D.Sound d) (hb : B.Sound b) :
    (smoothMomentCalc dest k U D B).Sound (smoothMoment dest (point k) (point (k+1)) u d b) := by
  have hh := of_contains (halfBox_contains k)
  exact ((hu.mul hh).add ((hb.mul (hh.pow 3)).div sound_six)).add
    ((orientCalc_sound dest).mul ((hd.mul (hh.pow 2)).div sound_three))

theorem smoothMomentCalc_guard {dest : Bool} {k : ℕ} {U D B : Checked}
    (ok : (smoothMomentCalc dest k U D B).ok = true) : B.ok = true := by
  change (U.ok && true && (B.ok && true && true && decide
    ((6 : Checked).box.hi < 0 ∨ 0 < (6 : Checked).box.lo)) &&
    (orientCalc dest).ok.and ((D * wrap (halfBox k)^2 / 3).ok)) = true at ok
  simp only [Bool.and_eq_true] at ok
  exact ok.1.2.1.1.1

end WeightedHilbert.RegularMoment
