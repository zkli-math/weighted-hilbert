import WeightedHilbert.RegularMomentIntegrals

/-!
# Moment and cut enclosures on the global radial grid

The conclusions apply to arbitrary arrays containing the given positive
masses. Every division or logarithm used by an enclosure contributes to
the Boolean hypothesis `cellOK`.
-/
noncomputable section
namespace WeightedHilbert.RegularMoment
open Set Checked

variable {n k : ℕ} {m : Fin n → ℝ} {bm : Array Box}

theorem momentCalc_contains (dest : Bool) (hn : n ≤ 55) (hk : k < 608)
    (hm : ∀ j, 0 < m j) (hb : ∀ j : Fin n, bm[j.val]!.Contains (m j))
    (i : Fin n) (ok : (momentCalc dest n bm i k).ok = true) :
    (momentCalc dest n bm i k).box.Contains (moment dest m i (point k) (point (k+1))) := by
  let Y := centerBox k
  let X := spanBox k
  let s := skip k
  let M := wrap bm[i.val]!
  let B := baseCalc n bm i s Y
  let G := slopeCalc n bm i s Y
  let U := smoothCalc (near k) (wrap Y) M B
  let D := firstCalc (near k) (wrap Y) M B G
  let C := curvatureCalc (near k) (wrap X) M (baseCalc n bm i s X)
    (slopeCalc n bm i s X) (secondCalc n bm i s X)
  have hc := cell hn hk
  have hcOK : C.ok = true := by
    change ((singularCalc (near k) dest k).ok &&
      (smoothMomentCalc dest k U D C).ok) = true at ok
    exact smoothMomentCalc_guard (Bool.and_eq_true_iff.mp ok).2
  have hC : ∀ x ∈ Ioo (point k) (point (k+1)), C.Sound (chartSecond m i s (near k) x) := by
    intro x hx
    have hX := spanBox_contains hx
    exact curvatureCalc_sound (near k) (of_contains hX) (of_contains (hb i))
      (baseCalc_sound hb i s hX) (slopeCalc_sound hb i s hX) (secondCalc_sound hb i s hX)
  have hint := enclose hc hm i (near k) dest (lo := Box.val C.box.lo) (hi := Box.val C.box.hi)
    (fun x hx => hC x hx hcOK)
  have hY := centerBox_contains k
  have hU := smoothCalc_sound (near k) (of_contains hY) (of_contains (hb i))
    (baseCalc_sound hb i s hY)
  have hD := firstCalc_sound (near k) (of_contains hY) (of_contains (hb i))
    (baseCalc_sound hb i s hY) (slopeCalc_sound hb i s hY)
  have hform (b : ℝ) (h : C.Sound b) :=
    ((singularCalc_sound (near k) dest k).add (smoothMomentCalc_sound dest k hU hD h)) ok
  have hmid := hC _ (center_mem hc.lt)
  exact ⟨(hform _ hmid.lo).1.trans hint.1, hint.2.trans (hform _ hmid.hi).2⟩

theorem left_contains (hn : n ≤ 55) (hk : k < 608) (hm : ∀ j, 0 < m j)
    (hb : ∀ j : Fin n, bm[j.val]!.Contains (m j)) (i : Fin n) (ok : cellOK n bm i k = true) :
    (leftBox n bm i k).Contains (left m i (point k) (point (k+1))) := by
  rw [cellOK, Bool.and_eq_true, Bool.and_eq_true] at ok
  exact momentCalc_contains false hn hk hm hb i ok.1.1

theorem right_contains (hn : n ≤ 55) (hk : k < 608) (hm : ∀ j, 0 < m j)
    (hb : ∀ j : Fin n, bm[j.val]!.Contains (m j)) (i : Fin n) (ok : cellOK n bm i k = true) :
    (rightBox n bm i k).Contains (right m i (point k) (point (k+1))) := by
  rw [cellOK, Bool.and_eq_true, Bool.and_eq_true] at ok
  exact momentCalc_contains true hn hk hm hb i ok.1.2

theorem cut_contains (hn : n ≤ 55) (hk : k < 608)
    (hb : ∀ j : Fin n, bm[j.val]!.Contains (m j)) (i : Fin n) (ok : cellOK n bm i k = true)
    (hl : 1/2 ≤ point k) {v : ℝ} (hv : v ∈ Ioo (point k) (point (k+1))) :
    (cutBox n bm i k).Contains (Regular.K m i v) := by
  have he : ¬ edge k < 16 := by
    unfold point at hl
    exact not_lt_of_ge (by exact_mod_cast (show (16:ℝ) ≤ edge k by linarith))
  rw [cellOK, Bool.and_eq_true, cutCalc, if_neg he] at ok
  rw [cutBox, cutCalc, if_neg he]
  exact range_contains ((cell hn hk).order hv) hb i (spanBox_contains hv) ok.2

end WeightedHilbert.RegularMoment
