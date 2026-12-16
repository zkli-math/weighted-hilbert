import WeightedHilbert.ActiveSlopes

/-!
# Enclosing the two slopes

The residuals of the two linear systems already give intervals for
each mass. A few additions, multiplications and divisions suffice for
the slopes. These checks reduce in the kernel.
-/
noncomputable section
namespace WeightedHilbert.Mixture
open Regular

/-- The share of the weighted mass at length 42. -/
def share (a : ℝ) := -speed 43 a / (speed 42 a - speed 43 a)

namespace Enclosures

def sum (f : ℕ → Box) : ℕ → Box
  | 0 => 0
  | i+1 => sum f i + f i

def endBox (n i : ℕ) : Box :=
  Box.rat 1 ((i:ℤ)+1) + Box.rat 1 ((n:ℤ)-i)

def totalBox (n : ℕ) : Box := sum (fun i => (massBoxes n)[i]!) n

def priceBox (n : ℕ) : Box := sum (fun i => endBox n i * (massBoxes n)[i]!) n

def speedBox (n : ℕ) : Box := (priceBox n - ((n:Box)+1)) / totalBox n

def shareBox : Box := -speedBox 43 / (speedBox 42 - speedBox 43)

theorem contains_sum {n : ℕ} (f : ℕ → Box) (g : Fin n → ℝ)
    (h : ∀ i, (f i.val).Contains (g i)) : (sum f n).Contains (∑ i, g i) := by
  induction n with
  | zero => simpa only [Finset.univ_eq_empty, Finset.sum_empty] using
      (show (sum f 0).Contains 0 from Box.contains_zero)
  | succ k ih =>
    rw [Fin.sum_univ_castSucc,sum]
    exact (ih (fun i => g i.castSucc) fun i => h i.castSucc).add (h (Fin.last k))

theorem endBox_contains {n : ℕ} (i : Fin n) :
    (endBox n i.val).Contains (endWeight n i) := by
  have h₁ := Box.contains_rat 1 ((i.val:ℤ)+1) (by omega)
  have h₂ := Box.contains_rat 1 ((n:ℤ)-i.val) (by omega)
  simpa only [endBox,endWeight,Int.cast_sub,Int.cast_natCast,Int.cast_add,
    Int.cast_one] using h₁.add h₂

set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

theorem denom (n : ℕ) (hn : n = 42 ∨ n = 43) : 0 < (totalBox n).lo := by
  rcases hn with rfl|rfl <;> decide +kernel

theorem contains_speed {n : ℕ} {a : ℝ} (h : TestPoint a) (hn : n = 42 ∨ n = 43) :
    (speedBox n).Contains (speed n a) := by
  have hm := Q_masses (by omega : 33 ≤ n) (by omega) h (solves' hn h)
  have ht : (totalBox n).Contains (total n a) :=
    contains_sum (fun i => (massBoxes n)[i]!) (mass (vector n a)) hm
  have hp : (priceBox n).Contains (diag n (vector n a)) :=
    contains_sum (fun i => endBox n i * (massBoxes n)[i]!)
      (fun i => endWeight n i * mass (vector n a) i)
      (fun i => (endBox_contains i).mul (hm i))
  exact (hp.sub ((Box.contains_nat n).add Box.contains_one)).div ht (Or.inr (denom n hn))

theorem box_tests :
    0 < (speedBox 42).lo ∧ (speedBox 43).hi < 0 ∧
    0 < (speedBox 42 - speedBox 43).lo ∧
    (Box.rat 5946437364 (10^10)).hi < shareBox.lo ∧
    shareBox.hi < (Box.rat 5946437365 (10^10)).lo := by
  decide +kernel

end Enclosures

open Enclosures

theorem signs {a : ℝ} (h : TestPoint a) : 0 < speed 42 a ∧ speed 43 a < 0 :=
  ⟨(contains_speed h (Or.inl rfl)).pos box_tests.1,
   (contains_speed h (Or.inr rfl)).neg_of_hi box_tests.2.1⟩

theorem share_digits {a : ℝ} (h : TestPoint a) :
    5946437364/10^10 < share a ∧ share a < 5946437365/10^10 := by
  have hl := Box.contains_rat 5946437364 (10^10) (by norm_num)
  have hr := Box.contains_rat 5946437365 (10^10) (by norm_num)
  have hi := contains_speed h (Or.inl rfl)
  have hj := contains_speed h (Or.inr rfl)
  have hx : shareBox.Contains (share a) := hj.neg.div (hi.sub hj) (Or.inr box_tests.2.2.1)
  obtain ⟨hl',hr'⟩ := box_tests.2.2.2
  constructor
  · convert hl.2.trans_lt ((Box.val_mono hl').trans_le hx.1) using 1
    norm_num
  · convert hx.2.trans_lt ((Box.val_mono hr').trans_le hr.1) using 1
    norm_num

end WeightedHilbert.Mixture
