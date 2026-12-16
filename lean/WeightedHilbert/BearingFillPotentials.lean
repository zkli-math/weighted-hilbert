import WeightedHilbert.BearingFillOrder

/-!
# Reciprocal and logarithmic endpoint comparisons

On the left of the two sites the logarithmic potential is log(1+u),
where u is a nonnegative multiple of the first reciprocal potential.
On the right its negative has the same representation using the other
site. The elementary bound on increments of log on [1,∞) gives the
mixed comparison with the sum of the two scalar remainders.
-/
noncomputable section
namespace WeightedHilbert.Bearing.Fill
open Finset Profile
open scoped Classical

def reciprocal (p z : ℝ) : ℝ := 1/(p-z)
def logView (p q z : ℝ) : ℝ := Real.log (q-z) - Real.log (p-z)

variable {k l n : ℕ} {A : Row k} {B : Row l} {p q : ℝ}

lemma reciprocal_potential (hl : B.left < p) (hr : p < B.right) :
    Potential B (reciprocal p) where
  low h h' := one_div_le_one_div_of_le (sub_pos.mpr (h'.trans_lt hl))
    (sub_le_sub_left h p)
  high h h' := one_div_le_one_div_of_neg_of_le (sub_neg.mpr (hr.trans_le h))
    (sub_le_sub_left h' p)
  pos h := div_nonneg zero_le_one (sub_nonneg.mpr (h.trans hl.le))
  neg h := div_nonpos_of_nonneg_of_nonpos zero_le_one (sub_nonpos.mpr (hr.le.trans h))

lemma reciprocal_inside (B : Row l) (p : ℝ) :
    reciprocal p B.left - reciprocal p B.right = B.inside p := by
  rw [Row.inside, reciprocal, reciprocal, ← neg_sub B.right p, div_neg]
  ring

lemma reciprocal_outside (A : Row k) (p : ℝ) :
    reciprocal p A.right - reciprocal p A.left = A.outside p := by
  rw [Row.outside, reciprocal, reciprocal,
    ← neg_sub A.right p, ← neg_sub A.left p,div_neg,div_neg]
  ring

lemma log_inc {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    Real.log x ≤ Real.log y ∧ Real.log y - Real.log x ≤ y - x := by
  have hx' : 0 < x := by linarith
  have hy := hx'.trans_le hxy
  refine ⟨Real.log_le_log hx' hxy,?_⟩
  rw [← Real.log_div hy.ne' hx'.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos hy hx')).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hx']
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hx)]

lemma log_low {z : ℝ} (hz : z < p) (hpq : p < q) :
    logView p q z = Real.log (1+(q-p)*reciprocal p z) := by
  rw [logView, ← Real.log_div (sub_ne_zero.mpr (hz.trans hpq).ne')
    (sub_ne_zero.mpr hz.ne'),reciprocal]
  congr 1
  have h := sub_ne_zero.mpr hz.ne'
  field_simp
  ring

lemma log_high {z : ℝ} (hpq : p < q) (hz : q < z) :
    -logView p q z = Real.log (1-(q-p)*reciprocal q z) := by
  rw [logView, neg_sub, ← Real.log_div (sub_ne_zero.mpr (hpq.trans hz).ne)
    (sub_ne_zero.mpr hz.ne),reciprocal]
  congr 1
  have h := sub_ne_zero.mpr hz.ne
  field_simp
  ring

lemma log_potentials (hl : B.left < p) (hpq : p < q) (hr : q < B.right) :
    Potential B (logView p q) ∧
    Potential B (fun z => (q-p)*(reciprocal p z + reciprocal q z) - logView p q z) := by
  have fp := reciprocal_potential hl (hpq.trans hr)
  have fq := reciprocal_potential (hl.trans hpq) hr
  have hg := (sub_pos.mpr hpq).le
  have low {z w : ℝ} (h : z ≤ w) (hw : w ≤ B.left) :
      logView p q z ≤ logView p q w ∧
      logView p q w - logView p q z ≤
        (q-p)*(reciprocal p w + reciprocal q w) - (q-p)*(reciprocal p z + reciprocal q z) := by
    rw [log_low ((h.trans hw).trans_lt hl) hpq, log_low (hw.trans_lt hl) hpq]
    obtain ⟨h₁,h₂⟩ := log_inc (le_add_of_nonneg_right (mul_nonneg hg (fp.pos (h.trans hw))))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (fp.low h hw) hg))
    exact ⟨h₁,by linarith only [h₂,mul_le_mul_of_nonneg_left (fq.low h hw) hg]⟩
  have high {z w : ℝ} (hz : B.right ≤ z) (h : z ≤ w) :
      logView p q z ≤ logView p q w ∧
      logView p q w - logView p q z ≤
        (q-p)*(reciprocal p w + reciprocal q w) - (q-p)*(reciprocal p z + reciprocal q z) := by
    have h₁ := log_high hpq (hr.trans_le hz)
    have h₂ := log_high hpq (hr.trans_le (hz.trans h))
    have h₃ : 1 ≤ 1 - (q-p)*reciprocal q w :=
      by linarith only [mul_nonpos_of_nonneg_of_nonpos hg (fq.neg (hz.trans h))]
    obtain ⟨h₄,h₅⟩ := log_inc h₃ (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (fq.high hz h) hg) 1)
    constructor <;> linarith only [h₁,h₂,h₄,h₅,mul_le_mul_of_nonneg_left (fp.high hz h) hg]
  have pos {z : ℝ} (hz : z ≤ B.left) :
      0 ≤ logView p q z ∧ logView p q z ≤ (q-p)*(reciprocal p z + reciprocal q z) := by
    rw [log_low (hz.trans_lt hl) hpq]
    have h₁ := le_add_of_nonneg_right (a := (1:ℝ)) (mul_nonneg hg (fp.pos hz))
    refine ⟨Real.log_nonneg h₁,?_⟩
    linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h₁),mul_nonneg hg (fq.pos hz)]
  have neg {z : ℝ} (hz : B.right ≤ z) :
      logView p q z ≤ 0 ∧ (q-p)*(reciprocal p z + reciprocal q z) ≤ logView p q z := by
    have h₁ := log_high hpq (hr.trans_le hz)
    have h₂ : 1 ≤ 1 - (q-p)*reciprocal q z :=
      by linarith only [mul_nonpos_of_nonneg_of_nonpos hg (fq.neg hz)]
    constructor
    · linarith only [h₁,Real.log_nonneg h₂]
    · linarith only [h₁,Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h₂),
        mul_nonpos_of_nonneg_of_nonpos hg (fp.neg hz)]
  refine ⟨⟨fun h h' => (low h h').1, fun h h' => (high h h').1,
      fun h => (pos h).1, fun h => (neg h).1⟩, ?_⟩
  constructor
  · intro z w h h'
    linarith only [(low h h').2]
  · intro z w h h'
    linarith only [(high h h').2]
  · exact fun h => sub_nonneg.mpr (pos h).2
  · exact fun h => sub_nonpos.mpr (neg h).2

lemma twist_eq (hl : p ≠ A.left) (hr : p ≠ A.right) :
    A.twist p = Real.log (p-A.left) - Real.log (p-A.right) := by
  rw [Row.twist,Real.log_div (sub_ne_zero.mpr hl) (sub_ne_zero.mpr hr.symm),
    ← neg_sub p A.right, Real.log_neg_eq_log]

lemma log_rotation (hp : p ≠ A.left ∧ p ≠ A.right) (hq : q ≠ A.left ∧ q ≠ A.right) :
    logView p q A.right - logView p q A.left = A.rotate p q := by
  rw [logView,logView,Row.rotate,twist_eq hp.1 hp.2,twist_eq hq.1 hq.2]
  ring


variable {b x : Fin n → ℝ} {s : Finset (Block b)} {T : Block b}

lemma log_bounds (h : Layout x b s) (ht : T ∈ s)
    (hl : (row x T).left < p) (hpq : p < q) (hr : q < (row x T).right) :
    0 ≤ uncovered x s T (logView p q) ∧
    uncovered x s T (logView p q) ≤ (q-p) *
      (uncovered x s T (reciprocal p) + uncovered x s T (reciprocal q)) := by
  obtain ⟨h₁,h₂⟩ := log_potentials hl hpq hr
  have hu := uncovered_nn h ht h₂
  rw [uncovered_sub,uncovered_mul,uncovered_add] at hu
  exact ⟨uncovered_nn h ht h₁,sub_nonneg.mp hu⟩

end WeightedHilbert.Bearing.Fill
