import WeightedHilbert.ExampleCharges
import WeightedHilbert.Basic

/-!
# Soundness of the integer comparisons

The offset is large enough that the subtraction in the natural numbers
in entry never truncates a negative answer. We round the contribution
of a pair down and that of an individual site up.
-/
noncomputable section
open ComplexConjugate
namespace WeightedHilbert.Example

variable {p q : Site} {L : List Site}

def coeff (p : Site) : ℂ := ⟨p.re, p.im⟩
def term (p q : Site) : ℝ :=
  (Complex.I * conj (coeff p) * coeff q / (((p.x:ℝ)-q.x : ℝ) : ℂ)).re

lemma term_real (p q : Site) :
    term p q = ((p.re:ℝ)*q.im - (p.im:ℝ)*q.re) / ((q.x:ℝ)-p.x) := by
  rw [term, Complex.div_ofReal_re]
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.I_re,Complex.I_im,coeff]
  rw [← neg_div_neg_eq]
  ring

lemma term_symm (p q : Site) : term p q = term q p := by
  rw [term_real,term_real,← neg_div_neg_eq]
  ring

lemma term_self (p : Site) : term p p = 0 := by simp [term_real]

lemma site_ok (h : valid L = true) (hp : p ∈ L) : within p = true := by
  induction L with
  | nil => cases hp
  | cons q L ih =>
    rw [valid_cons,Bool.and_eq_true,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1.1
    exact ih h.2 hp

lemma within_iff (p : Site) :
    within p = true ↔ 0 < p.r ∧ p.a ≤ 2*shift ∧ p.b ≤ 2*shift := decide_eq_true_iff

lemma apart_iff (p q : Site) :
    apart p q = true ↔ p.x + p.r ≤ q.x ∧ p.x + q.r ≤ q.x := decide_eq_true_iff

lemma separated (h : valid L = true) : L.Pairwise (fun p q => apart p q = true) := by
  induction L with
  | nil => exact .nil
  | cons p L ih =>
    rw [valid_cons,Bool.and_eq_true,Bool.and_eq_true] at h
    have hs := ih h.2
    refine .cons (fun q hq => ?_) hs
    cases L with
    | nil => cases hq
    | cons z L =>
      have hz : apart p z = true := h.1.2
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hz
      have h' := (apart_iff z q).mp ((List.pairwise_cons.mp hs).1 q hq)
      rw [apart_iff] at hz ⊢
      omega

lemma lt_of_apart (hp : within p = true) (h : apart p q = true) : p.x < q.x :=
  (Nat.lt_add_of_pos_right ((within_iff p).mp hp).1).trans_le ((apart_iff p q).mp h).1

lemma fee_le (h : within p = true) :
    Complex.normSq (coeff p) / (p.r:ℝ) ≤ (price p:ℝ) := by
  have hp := ((within_iff p).mp h).1
  have he := Int.ediv_mul_le (-(p.re^2 + p.im^2)) (show (p.r:ℤ) ≠ 0 by positivity)
  have he' : 0 ≤ price p * (p.r:ℤ) - p.re*p.re - p.im*p.im := by
    rw [price,neg_mul]
    linarith only [he]
  rw [div_le_iff₀ (by positivity)]
  simp only [coeff, Complex.normSq_apply]
  have hx : p.re*p.re + p.im*p.im ≤ price p * (p.r:ℤ) := by linarith only [he']
  exact_mod_cast hx

private lemma no_truncation (hp : within p = true) (hq : within q = true)
    (h : p.x < q.x) :
    p.b * q.a + (p.a + q.b)*shift ≤ (q.x-p.x)*offset + (p.a*q.b+(p.b+q.a)*shift) := by
  obtain ⟨_,hp₁,hp₂⟩ := (within_iff p).mp hp
  obtain ⟨_,hq₁,hq₂⟩ := (within_iff q).mp hq
  have hb := Nat.add_le_add (Nat.mul_le_mul hp₂ hq₁)
    (Nat.mul_le_mul_right shift (Nat.add_le_add hp₁ hq₂))
  exact hb.trans ((show (2*shift)*(2*shift)+(2*shift+2*shift)*shift ≤ offset by decide).trans
    ((Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt h)).trans (Nat.le_add_right _ _)))

theorem entry_le (hp : within p = true) (hq : within q = true) (h : p.x < q.x) :
    (entry p q : ℝ) ≤ 2*offset + 2*term p q := by
  let d := q.x - p.x
  let u := p.a*q.b + (p.b+q.a)*shift
  let v := p.b*q.a + (p.a+q.b)*shift
  have hb : entry p q * d ≤ (d*offset+u-v)*2 :=
    Nat.div_mul_le_self ((d*offset+u-v)*2) d
  have h' : (entry p q : ℝ)*d ≤ (((d*offset+u-v:ℕ):ℝ))*2 := by exact_mod_cast hb
  rw [Nat.cast_sub (show v ≤ d*offset+u from no_truncation hp hq h)] at h'
  dsimp [d,u,v] at h'
  rw [Nat.cast_sub h.le] at h'
  push_cast [Nat.cast_sub h.le] at h'
  rw [term_real,← mul_div_assoc,← sub_le_iff_le_add', le_div_iff₀]
  · simp only [Site.re,Site.im]
    push_cast
    linarith only [h']
  · exact sub_pos.mpr (by exact_mod_cast h)

end WeightedHilbert.Example
