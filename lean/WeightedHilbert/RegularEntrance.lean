import WeightedHilbert.ExteriorBound
import WeightedHilbert.RegularEntranceCheck
import WeightedHilbert.RegularChanges
import WeightedHilbert.RegularSystem

/-!
# From the entrance test to the regular rows

This module links Appendix C.2 with the common end data and the exact
grid solution. The exterior estimate uses the kernel calculation.
The alternative proof by moments is included as an independent route.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.RegularEntrance
open Stopping Strings Regular RegularChanges

variable {n : ℕ} {a : ℝ} {u : Fin n → ℂ} {L R : ℕ → ℕ → Box} {bm : Array Box}
  {E raw : Ends} {pieces : ℕ}

/-- The closed-interval computation controls the price arbitrarily close
to the singular endpoint, using the exact grid budget there. -/
theorem entrance_by_moments (hn : 33 ≤ n) (hn' : n ≤ 55) (ha : TestPoint a)
    (hu : Q n a (regularLevel n a) u = 1) (hm : ∀ i, 0 < mass u i)
    (hb : ∀ i : Fin n, bm[i.val]!.Contains (mass u i)) (h : Moments (mass u) L R)
    (hcheck : check n bm L R pieces = true)
    (i : Fin n) (hi : i.val = 0) (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) (1/200)) :
    (1-y) * B (ray (mass u) (2*Real.pi*a) i) (ray (mass u) (2*Real.pi*a) i.rev) y 1 ≤
      2*Real.pi*a := by
  have hmax := phase_max_of_solution (Q_bound hn hn' ha) (Q_cauchy hu)
  have href := Q_symmetry hn hn' ha hu
  have hE := Q_budget (regular_model hn hn' ha) ha.pos hu
  refine small_entry hmax hm href hE (fun z hz => ?_) i hi hy
  exact (check_sound hm href (K_int hmax hm) hb h hcheck z hz).le.trans (by norm_num)

/-- At small arguments the estimate follows directly from the residues. -/
theorem entrance_checked (hn : 33 ≤ n) (hn' : n ≤ 55) (ha : TestPoint a)
    (hu : Q n a (regularLevel n a) u = 1)
    (i : Fin n) (hi : i.val = 0) (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) (1/200)) :
    (1-y) * B (ray (mass u) (2*Real.pi*a) i) (ray (mass u) (2*Real.pi*a) i.rev) y 1 ≤
      2*Real.pi*a := by
  simpa only [zero_mul,add_zero] using
    Exterior.entry hn hn' ha hu i hi hy (δ := 0) zero_le_one

/-- The analytic interface for a whole regular string. -/
theorem rows_checked (hn : 33 ≤ n) (hn' : n ≤ 55) (ha : TestPoint a)
    (hu : Q n a (regularLevel n a) u = 1) (hm : ∀ i, 0 < mass u i)
    (hD : Common E (2*Real.pi*a)) (hM : raw.M 1 ≤ E.M 1)
    (hZ : ∀ z ∈ Icc (0 : ℝ) 1, raw.Z 1 z ≤ E.Z 1 z)
    (hz : ∀ z ∈ Icc (0 : ℝ) (1/1000), (1-z)*E.Z 1 z = 2*Real.pi*a)
    (hs : ∀ i j : Fin n, i.val + 1 = j.val → Smooth (mass u) (2*Real.pi*a) i j)
    (he : ∀ i : Fin n, i.val = 0 → BroadEntry raw
      (ray (mass u) (2*Real.pi*a) i) (ray (mass u) (2*Real.pi*a) i.rev)) :
    RegularRows E (regularLevel n a) (ray (mass u) (2*Real.pi*a)) :=
  rows (Q_bound hn hn' ha) (Q_cauchy hu) hm (Q_symmetry hn hn' ha hu) hD hs
    fun i hi => regular_entry hM hZ hz
      (entrance_checked hn hn' ha hu i hi) (he i hi)

end WeightedHilbert.RegularEntrance
