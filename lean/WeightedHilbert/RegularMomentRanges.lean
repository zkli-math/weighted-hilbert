import WeightedHilbert.RegularMomentCheckedReal
import Arithmetic.RegularMomentData
import WeightedHilbert.RegularMomentEnclosure

/-!
# Sound enclosures of K and of its two smooth charts

For a fixed set of later starts the formulas have no discontinuities caused
by the ordering. The enclosed displacement determines the denominator in
the actual K formula only after the separate order check.
-/
noncomputable section
namespace WeightedHilbert.RegularMoment
open Checked

variable {n s : ℕ} {m : Fin n → ℝ} {bm : Array Box} {X : Box} {v : ℝ}

theorem poolCalc_sound (hb : ∀ j : Fin n, bm[j.val]!.Contains (m j))
    (i : Fin n) (s d : ℕ) (hx : X.Contains v) :
    (poolCalc n bm i s d X).Sound (pool m i s d v) := by
  unfold poolCalc pool
  apply total_sound
  intro j
  by_cases hj : j.val < i.val ∨ i.val+s < j.val
  · simp only [if_pos hj]
    have hd := Box.contains_int ((j.val:ℤ) - i.val)
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hd
    have ho := (of_contains hd).sub (of_contains hx)
    simpa only [offset, div_eq_mul_inv, inv_pow] using
        (of_contains (hb j)).mul (ho.inv.pow d)
  · simp only [if_neg hj]
    exact sound_zero

theorem baseCalc_sound (hb : ∀ j : Fin n, bm[j.val]!.Contains (m j))
    (i : Fin n) (s : ℕ) (hx : X.Contains v) :
    (baseCalc n bm i s X).Sound (base m i s v) :=
  sound_one.add (poolCalc_sound hb i s 2 hx)

theorem slopeCalc_sound (hb : ∀ j : Fin n, bm[j.val]!.Contains (m j))
    (i : Fin n) (s : ℕ) (hx : X.Contains v) :
    (slopeCalc n bm i s X).Sound (baseSlope m i s v) :=
  sound_two.mul (poolCalc_sound hb i s 3 hx)

theorem secondCalc_sound (hb : ∀ j : Fin n, bm[j.val]!.Contains (m j))
    (i : Fin n) (s : ℕ) (hx : X.Contains v) :
    (secondCalc n bm i s X).Sound (baseSecond m i s v) :=
  sound_six.mul (poolCalc_sound hb i s 4 hx)

section Elementary
variable {V M B G H : Checked} {w b g h : ℝ}

theorem smoothCalc_sound (small : Bool) (hv : V.Sound v) (hm : M.Sound w) (hb : B.Sound b) :
    (smoothCalc small V M B).Sound (smooth small v w b) := by
  cases small
  · exact (sound_one.add (hm.div (hb.mul (hv.pow 2)))).log
  · exact ((hv.pow 2).add (hm.div hb)).log

theorem firstCalc_sound (small : Bool) (hv : V.Sound v) (hm : M.Sound w)
    (hb : B.Sound b) (hg : G.Sound g) :
    (firstCalc small V M B G).Sound (slope small v w b g) := by
  cases small
  · have hu := hm.div (hb.mul (hv.pow 2))
    exact (hu.div (sound_one.add hu)).neg.mul ((sound_two.div hv).add (hg.div hb))
  · have hu := hm.div hb
    exact ((sound_two.mul hv).sub (hu.mul (hg.div hb))).div ((hv.pow 2).add hu)

theorem curvatureCalc_sound (small : Bool) (hv : V.Sound v) (hm : M.Sound w)
    (hb : B.Sound b) (hg : G.Sound g) (hh : H.Sound h) :
    (curvatureCalc small V M B G H).Sound (second small v w b g h) := by
  have hz := hg.div hb
  cases small
  · have hu := hm.div (hb.mul (hv.pow 2))
    have ht := hu.div (sound_one.add hu)
    have hd := (sound_two.div hv).add hz
    exact ht.mul ((((sound_two.div (hv.pow 2)).add (hz.mul hz)).sub (hh.div hb)).add
      (((sound_one.sub ht).mul hd).mul hd))
  · have hu := hm.div hb
    have hw := (hv.pow 2).add hu
    have hd := ((sound_two.mul hv).sub (hu.mul hz)).div hw
    exact ((sound_two.add (hu.mul (((sound_two.mul hz).mul hz).sub (hh.div hb)))).div hw).sub
      (hd.mul hd)

end Elementary

theorem range_contains (ho : InOrder n s v)
    (hb : ∀ j : Fin n, bm[j.val]!.Contains (m j))
    (i : Fin n) (hx : X.Contains v) (ok : rangeOK n bm i s X = true) :
    (rangeBox n bm i s X).Contains (Regular.K m i v) := by
  rw [K_formula m i ho]
  exact smoothCalc_sound false (of_contains hx) (of_contains (hb i)) (baseCalc_sound hb i s hx) ok

end WeightedHilbert.RegularMoment
