import WeightedHilbert.Boundary
import WeightedHilbert.TabSegments

/-!
# The entrance from the ordinary table to a regular string

A piecewise linear function on a closed interval reaches its minimum
at an endpoint or at a knot. The rightmost piece is constant. This is
the only information about the table needed for the large-y entrance.
-/

noncomputable section
open Set
namespace WeightedHilbert.Boundary
open Strings Tab Stopping Regular

private theorem leastKnot_le (f : ℚ → ℚ) (a b u : ℚ) (xs : List ℚ) :
    leastKnot f a b u xs ≤ u ∧
      ∀ q ∈ xs, a ≤ q → q ≤ b → leastKnot f a b u xs ≤ f q := by
  induction xs with
  | nil => simp [leastKnot]
  | cons x xs ih =>
    have ht : leastKnot f a b u (x::xs) ≤ leastKnot f a b u xs := by
      rw [leastKnot]
      split
      · exact min_le_right _ _
      · exact le_rfl
    refine ⟨ht.trans ih.1,?_⟩
    intro q hq ha hb
    rcases List.mem_cons.mp hq with rfl | hm
    · rw [leastKnot]
      simp only [if_pos (And.intro ha hb)]
      exact min_le_left _ _
    · exact ht.trans (ih.2 q hm ha hb)

private theorem line_eq (q : ℚ) : (lineOne q : ℝ) = raw.Z 1 q :=
  cast_lineQ Data.X Data.Z1.toList q

private theorem line_cap (hv : lineCheck Data.X Data.Z1.toList = true) (z : ℝ) :
    raw.Z 1 (min z (1/2)) = raw.Z 1 z := by
  rcases le_total z (1/2) with hz|hz
  · rw [min_eq_left hz]
  · rw [min_eq_right hz]
    exact (line_flat hv hz).symm

theorem least_by_knots (hv : lineCheck Data.X Data.Z1.toList = true)
    {a b : ℚ} {z : ℝ} (ha : 0 ≤ (a:ℝ)) (hz : z ∈ Icc (a:ℝ) b) :
    (leastValue a b : ℝ) ≤ raw.Z 1 z := by
  obtain ⟨hp,hq⟩ := leastKnot_le lineOne a b (min (lineOne a) (lineOne b)) Data.X
  have h₁ : (leastValue a b : ℝ) ≤ raw.Z 1 a := by
    rw [← line_eq]
    exact Rat.cast_le.mpr (hp.trans (min_le_left _ _))
  have h₂ : (leastValue a b : ℝ) ≤ raw.Z 1 b := by
    rw [← line_eq]
    exact Rat.cast_le.mpr (hp.trans (min_le_right _ _))
  have hh : Pieces (knots Data.X) (raw.Z 1) := (profile_of_lineCheck hv).pieces
  rw [← line_cap hv z]
  apply hh.lower_bound (l := min (a:ℝ) (1/2)) (h := min (b:ℝ) (1/2))
    (le_min ha (by norm_num)) (min_le_right _ _)
    (by rwa [line_cap hv]) (by rwa [line_cap hv]) _
    ⟨min_le_min_right _ hz.1,min_le_min_right _ hz.2⟩
  rintro _ ⟨q,hqm,rfl⟩ h₃ h₄
  have haq := (min_lt_iff.mp h₃).resolve_right (lt_min_iff.mp h₄).2.not_gt
  have hqb := (lt_min_iff.mp h₄).1
  rw [← line_eq]
  exact Rat.cast_le.mpr (hq q hqm (Rat.cast_le.mp haq.le) (Rat.cast_le.mp hqb.le))

private theorem arg_cast (q : ℚ) : (arg q : ℝ) = w σ q := by
  norm_num [arg,den,w,σ]

private theorem den_cast (q : ℚ) : (den q : ℝ) = 1-(1-σ)*(q:ℝ) := by
  norm_num [den,σ]

private theorem den_pos {x : ℝ} (h : x ≤ 1) : 0 < 1-(1-σ)*x := by
  unfold σ
  linarith

private theorem arg_pos {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 1) : 0 ≤ w σ x :=
  div_nonneg (mul_nonneg sigma_pos.le hl) (den_pos hr).le

private theorem arg_mono {x y : ℝ} (h : x ≤ y) (hy : y ≤ 1) :
    w σ x ≤ w σ y := by
  rw [w,w,div_le_div_iff₀ (den_pos (h.trans hy)) (den_pos hy)]
  linarith only [mul_le_mul_of_nonneg_left h sigma_pos.le]

theorem amount_contains (q : ℚ) : (amount q).Contains (q : ℝ) := by
  rw [Rat.cast_def]
  simpa only [Int.cast_natCast] using Box.contains_rat q.num q.den
    (Int.natCast_pos.mpr q.den_pos)

theorem price_bound (hv : lineCheck Data.X Data.Z1.toList = true)
    (l r : ℚ) (hl : 1/200 ≤ l) (_hlr : l < r) (hr : r ≤ 1)
    (y : ℝ) (hy : y ∈ Icc (l:ℝ) r) :
    Box.val (entrance l r).lo ≤ raw.Z 1 (w σ y)/(1-(1-σ)*y) := by
  have ha : 0 ≤ (l:ℝ) := Rat.cast_nonneg.mpr (le_trans (by norm_num) hl)
  have hb : (r:ℝ) ≤ 1 := by exact_mod_cast hr
  have hu := hy.2.trans hb
  have ht : w σ y ∈ Icc (arg l:ℝ) (arg r:ℝ) := by
    rw [arg_cast,arg_cast]
    exact ⟨arg_mono hy.1 hu,arg_mono hy.2 hb⟩
  have h₀ : 0 ≤ (arg l:ℝ) := by
    rw [arg_cast]
    exact arg_pos ha (hy.1.trans hu)
  have h₁ := least_by_knots hv h₀ ht
  have hw : w σ y ∈ Icc (0:ℝ) 1 := by
    refine ⟨arg_pos (ha.trans hy.1) hu, ?_⟩
    rw [w,div_le_one (den_pos hu)]
    linarith only [hu]
  have hz : 0 ≤ raw.Z 1 (w σ y) := ((profile_of_lineCheck hv).pos _ hw).le
  apply (amount_contains (leastValue (arg l) (arg r) / den l)).1.trans
  rw [Rat.cast_div,den_cast]
  apply (div_le_div_of_nonneg_right h₁ (den_pos (hy.1.trans hu)).le).trans
  apply div_le_div_of_nonneg_left hz (den_pos hu)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hy.1 (sub_nonneg.mpr sigma_lt_one.le)) _

end WeightedHilbert.Boundary
