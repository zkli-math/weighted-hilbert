import WeightedHilbert.TabPolynomialDomains

/-!
# Soundness of the complete univariate table check

Appendix D.4. The numerical obligation is the single Boolean equality
in d4_sound. The separate hypotheses identify the rows and supply the
chord bounds proved by the step-integral calculations.
-/
noncomputable section
open Set
namespace WeightedHilbert.Tab
open Strings

namespace D4

variable {d : D4Input} {R : ℕ → Row} {rev : ℕ → ℕ} {g : ℚ}

lemma Cover.entering (w : Cover d R rev) {j z : ℕ} {jobs : Array ℕ}
    (hw : ∀ c, batch d c = true → test d c jobs (enter d z 0 0) (.front g) = true)
    (hz : z < 4) (hg : 0 < g) (he : j ∈ jobs) (hj : j < d.rows.size) :
    EnterPoints (line d.X d.Z[z]!.toList) ((R j).target (R (rev j))) g := by
  intro y hy
  obtain ⟨c,hc,_⟩ := w.left y hy
  exact test_point (hw c hc.work) he hc.toAdmissiblePoint (w.outside z hz 0 0 j)
    (hc.receive j hj) hg (allowed_self hy.1.le rfl)

lemma Cover.flat (w : Cover d R rev) {j : ℕ}
    (hw : ∀ c, batch d c = true → c.a < 3/16 →
      test d c d.groups.inward[1]! (enter d 0 60600957202895 (-100)) (.plain false) = true)
    (he : j ∈ d.groups.inward[1]!) (hj : j < d.rows.size) :
    FlatPoints ((R j).target (R (rev j))) := by
  intro y hy
  obtain ⟨c,hc,ha⟩ := w.left y ⟨hy.1,hy.2.trans sigma_lt_one.le⟩
  have hcut : c.a < 3/16 := (Rat.cast_lt (K:=ℝ)).mp (by simpa [σ] using ha.trans_le hy.2)
  have hp := test_point (hw c hc.work hcut) he hc.toAdmissiblePoint
    (w.outside 0 (by decide) 60600957202895 (-100) j)
    (hc.receive j hj) trivial (allowed_self hy.1.le rfl)
  simpa [pay,enter,first,Point,D₀] using hp

structure Tests (d : D4Input) (c : Cell) : Prop where
  f1 : front d c d.groups.front1 1 = true
  fη : front d c d.groups.frontη (15/16) = true
  b1 : back d c d.groups.back1 (internal d) (23/32) 1 true = true
  bη : back d c d.groups.backη (internal d) (23/32) (15/16) true = true
  e0 : test d c d.groups.inward[0]! (enter d 1 0 0) (.front (3/16)) = true
  e1 : c.a < 3/16 →
    test d c d.groups.inward[1]! (enter d 0 60600957202895 (-100)) (.plain false) = true
  e2 : test d c d.groups.inward[2]! (enter d 3 0 0) (.front (23/32)) = true
  e3 : back d c d.groups.inward[3]! (enter d 2 d.M[2]!.num 0) (3/16) (23/32) false = true

lemma tests {c : Cell} (hc : batch d c = true) : Tests d c := by
  simp only [batch,Bool.and_eq_true,and_assoc] at hc
  obtain ⟨_,h1,h2,h3,h4,h5,h6,h7,h8⟩ := hc
  exact ⟨h1,h2,h3,h4,h5,fun h => by simpa only [if_pos h] using h6,h7,h8⟩

end D4

/-- Every listed comparison holds on its whole domain, including
the appropriate one-sided value at the jump. -/
theorem d4_sound (d : D4Input) (R : ℕ → Row) (rev : ℕ → ℕ) (Y : List ℚ)
    (J : ℚ → D4Values) (h : D4Bridge d R rev Y J) (hc : d4Check d Y J = true) :
    D4Points d R rev := by
  have w := D4.cover h hc
  constructor
  · exact fun _ _ => w.front (fun _ h => (D4.tests h).f1) (by norm_num)
  · exact fun _ _ => w.front (fun _ h => (D4.tests h).fη) (by norm_num)
  · intro i j he hi hj
    exact w.back (fun _ h => (D4.tests h).b1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [ρ]) he (w.inside i j hi) hj rfl
  · intro i j he hi hj
    exact w.back (fun _ h => (D4.tests h).bη) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [ρ]) he (w.inside i j hi) hj rfl
  · exact fun _ => w.entering (fun _ h => (D4.tests h).e0) (by decide) (by norm_num)
  · exact fun _ => w.flat (fun _ h => (D4.tests h).e1)
  · exact fun _ => w.entering (fun _ h => (D4.tests h).e2) (by decide) (by norm_num)
  · intro j he hj
    exact w.back (fun _ h => (D4.tests h).e3) (by norm_num) (by norm_num)
      (by norm_num) (by simp) he (w.outside 2 (by decide) _ _ j) hj rfl

end WeightedHilbert.Tab
