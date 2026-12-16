import WeightedHilbert.RegularEntrance
import WeightedHilbert.RegularEntranceFastData
import WeightedHilbert.RegularEntranceSymmetric

/-!
# Soundness of the single-comparison test

The secondary calculation avoids subdivision by using a single
bound for the reflected sum. Both tests use the same interval moments
and require only the strict comparisons displayed in their definitions.
-/
noncomputable section
open Set MeasureTheory
namespace WeightedHilbert.RegularEntrance
open Regular Stopping Strings RegularChanges

variable {n : ℕ} {m : Fin n → ℝ} {bm : Array Box} {L R : ℕ → ℕ → Box}

lemma scoreSite_contains {r : Numbers} {i : Fin n} (hr : Covers r m i) :
    (scoreSite n i.val r).Contains (siteLoss m i) := by
  have hc : (Box.rat ((n:ℤ)-1) 2).Contains (center n) := by
    simpa [center] using Box.contains_rat ((n:ℤ)-1) 2 (by norm_num)
  have hw := (Box.contains_nat i.val).sub hc
  have ha : (Box.rat 303 100).Contains (303/100) := by
    simpa using Box.contains_rat 303 100 (by norm_num)
  have hb : (Box.rat 311 100).Contains (311/100) := by
    simpa using Box.contains_rat 311 100 (by norm_num)
  have ht := (hw.mul hr.C).err_of_abs
    (show abs (abs (displacement i * linear m i)) ≤
      |((i.val:ℝ)-center n) * linear m i| by rw [abs_abs]; exact le_rfl)
  exact ((((hc.add Box.contains_one).pow 2).sub (ha.mul (hw.pow 2))).mul hr.B).sub
    (hb.mul ht)

lemma scoreBox_contains {r : Array Numbers} {M : Box} (hM : M.Contains (∑ i, m i))
    (hr : ∀ i : Fin n, Covers r[i.val]! m i) : (scoreBox n M r).Contains (score m) := by
  have ha : (Box.rat 38 1000).Contains (38/1000) := by
    simpa using Box.contains_rat 38 1000 (by norm_num)
  exact (total_fin (f := fun i => scoreSite n i r[i]!)
    (fun i => scoreSite_contains (hr i))).sub (ha.mul (hM.pow 2))

theorem fastCheck_sound (hm : ∀ i, 0 < m i) (href : ∀ i, m i.rev = m i)
    (hi : ∀ i, IntegrableOn (K m i) (Ioi 0))
    (hb : ∀ i : Fin n, bm[i.val]!.Contains (m i)) (h : Moments m L R)
    (hcheck : fastCheck n bm L R = true) : 500 < score m := by
  have ht := scoreBox_contains (massTotal_contains hb) (numbers_cover hm href hi hb h)
  simp only [fastCheck, decide_eq_true_eq] at hcheck
  have he : Box.val (500*Box.S) = 500 := by
    rw [Box.val, Int.cast_mul, mul_div_cancel_right₀ _ Box.real_S_pos.ne']
    norm_num
  exact he.symm.trans_lt ((Box.val_mono hcheck).trans_le ht.1)

variable {a : ℝ} {u : Fin n → ℂ} {E raw : Ends}

theorem entrance_fast (hn : 33 ≤ n) (hn' : n ≤ 55) (ha : TestPoint a)
    (hu : Q n a (regularLevel n a) u = 1) (hm : ∀ i, 0 < mass u i)
    (hb : ∀ i : Fin n, bm[i.val]!.Contains (mass u i)) (h : Moments (mass u) L R)
    (hcheck : fastCheck n bm L R = true)
    (i : Fin n) (hi : i.val = 0) (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) (1/200)) :
    (1-y) * B (ray (mass u) (2*Real.pi*a) i) (ray (mass u) (2*Real.pi*a) i.rev) y 1 ≤
      2*Real.pi*a := by
  have hmax := phase_max_of_solution (Q_bound hn hn' ha) (Q_cauchy hu)
  have href := Q_symmetry hn hn' ha hu
  have hE := Q_budget (regular_model hn hn' ha) ha.pos hu
  have hint := K_int hmax hm
  have hs := fastCheck_sound hm href hint hb h hcheck
  refine entry_of_score hn hn' hm href hint ?_ (by linarith) i hi hy
  rw [sum_moment hmax hm href, ← (reserve_integral hmax).2]
  exact reserve_bound hmax hE

theorem rows_fast (hn : 33 ≤ n) (hn' : n ≤ 55) (ha : TestPoint a)
    (hu : Q n a (regularLevel n a) u = 1) (hm : ∀ i, 0 < mass u i)
    (hb : ∀ i : Fin n, bm[i.val]!.Contains (mass u i)) (h : Moments (mass u) L R)
    (hcheck : fastCheck n bm L R = true)
    (hD : Common E (2*Real.pi*a)) (hM : raw.M 1 ≤ E.M 1)
    (hZ : ∀ z ∈ Icc (0 : ℝ) 1, raw.Z 1 z ≤ E.Z 1 z)
    (hz : ∀ z ∈ Icc (0 : ℝ) (1/1000), (1-z)*E.Z 1 z = 2*Real.pi*a)
    (hs : ∀ i j : Fin n, i.val + 1 = j.val → Smooth (mass u) (2*Real.pi*a) i j)
    (he : ∀ i : Fin n, i.val = 0 → BroadEntry raw
      (ray (mass u) (2*Real.pi*a) i) (ray (mass u) (2*Real.pi*a) i.rev)) :
    RegularRows E (regularLevel n a) (ray (mass u) (2*Real.pi*a)) :=
  rows (Q_bound hn hn' ha) (Q_cauchy hu) hm (Q_symmetry hn hn' ha hu) hD hs
    fun i hi => regular_entry hM hZ hz
      (entrance_fast hn hn' ha hu hm hb h hcheck i hi) (he i hi)

end WeightedHilbert.RegularEntrance
