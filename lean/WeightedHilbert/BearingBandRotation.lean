import WeightedHilbert.BearingBand
import WeightedHilbert.BearingBandBoxes
import WeightedHilbert.BoxLog
/-!
# Enclosing exp(i x) and the corrected coefficients

The only transcendental estimate needed for the rotation is the
linear approximation to the exponential with quadratic error.
-/
noncomputable section
open ComplexConjugate
namespace WeightedHilbert.Bearing.Band.Check

def Rect.Holds (R : Rect) (z : ℂ) := R.r.Contains z.re ∧ R.s.Contains z.im

variable {R P : Rect} {z w : ℂ} {X : Box} {t a μ : ℝ} {n : ℕ}

lemma Rect.Holds.mul (h : R.Holds z) (k : P.Holds w) :
    (product R P).Holds (z*w) :=
  ⟨(h.1.mul k.1).sub (h.2.mul k.2),(h.1.mul k.2).add (h.2.mul k.1)⟩

lemma Rect.Holds.det (h : R.Holds z) (k : P.Holds w) :
    (determinant R P).Contains (conj z * w).im := by
  rw [Complex.mul_im,Complex.conj_re,Complex.conj_im,neg_mul,← sub_eq_add_neg]
  exact (h.1.mul k.2).sub (h.2.mul k.1)

lemma step_correct (j : ℕ) (h : R.Holds (cis t)) :
    (step j R).Holds (cis (t*2^j)) := by
  induction j generalizing t R with
  | zero => simpa [step] using h
  | succ j ih =>
    have hf := h.mul h
    rw [← cis_mul] at hf
    rw [step,show t*2^(j+1) = (t+t)*2^j by ring]
    exact ih hf

lemma rotation_correct (hx : X.Contains t) (ht : |t| ≤ 4) :
    (rotation X).Holds (cis t) := by
  let s := t*((1:ℝ)/2^60)
  have hp : |s| ≤ 1/2^58 := by
    unfold s
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 1/2^60)]
    linarith
  have hn : ‖(s:ℂ)*Complex.I‖ = |s| := by
    rw [norm_mul, Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have h₁ : ‖(s:ℂ)*Complex.I‖ ≤ 1 := hn.le.trans (hp.trans (by norm_num))
  have he : ‖cis s - 1 - (s:ℂ)*Complex.I‖ ≤ 1/2^116 := by
    refine (Complex.norm_exp_sub_one_sub_id_le h₁).trans ?_
    rw [hn]
    exact (pow_le_pow_left₀ (abs_nonneg s) hp 2).trans (by norm_num)
  have hr := (Complex.abs_re_le_norm _).trans he
  have hi := (Complex.abs_im_le_norm _).trans he
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.I_re,Complex.ofReal_im,
    Complex.I_im,Complex.one_re,Complex.sub_im,Complex.one_im,Complex.mul_im,
    mul_zero,mul_one,sub_zero,add_zero] at hr hi
  have er : (Box.rat 1 (2^116)).Contains (1/2^116) := by
    convert Box.contains_rat 1 (2^116) (by norm_num) using 1
    norm_num
  have ra : (Box.rat 1 (2^60)).Contains (1/2^60) := by
    convert Box.contains_rat 1 (2^60) (by norm_num) using 1
    norm_num
  have hr' := Box.contains_one.add (er.err_of_abs (hr.trans (le_abs_self _)))
  have hi' := (hx.mul ra).add (er.err_of_abs (hi.trans (le_abs_self _)))
  rw [add_sub_cancel] at hr'
  change (_ : Box).Contains (s + ((cis s).im - s)) at hi'
  rw [add_sub_cancel] at hi'
  unfold rotation
  have h := step_correct 60 (R := ⟨1+(Box.rat 1 (2^116)).err,
    X*Box.rat 1 (2^60)+(Box.rat 1 (2^116)).err⟩) (t := s) ⟨hr',hi'⟩
  rwa [show s*2^60 = t by unfold s; ring] at h

lemma parameter_correct (hc : Crossing a μ) : parameter.Contains a := by
  have h : (Box.rat 9644941894941220982833938745136211430401 (10^40)).Contains Pencil.c := by
    convert Box.contains_rat 9644941894941220982833938745136211430401 (10^40) (by norm_num) using 1
    norm_num [Pencil.c]
  have e : (Box.rat 1 (10^35)).Contains (1/10^35) := by
    convert Box.contains_rat 1 (10^35) (by norm_num) using 1
    norm_num
  have hh := h.add (e.err_of_abs (hc.location.le.trans (le_abs_self _)))
  rwa [add_sub_cancel] at hh

lemma angle_correct (hc : Crossing a μ) (i : Fin n) :
    (angleBox n i.val).Contains (shift a i) := by
  have hl := Box.contains_logRatio ((i.val:Int)+1) ((n:Int)-(i.val:Int))
    (by omega) (by omega)
  push_cast at hl
  exact (parameter_correct hc).neg.mul hl

lemma seed_correct (hc : Crossing a μ) (hk : n = 42 ∨ n = 43) (i : Fin n) :
    (⟨Exterior.realBox n i.val,Exterior.imagBox n i.val⟩ : Rect).Holds
      (Mixture.vector n a i) := Exterior.coords (by omega) (by omega) hc.test (Mixture.solves' hk hc.test) i

lemma coeff_correct (hc : Crossing a μ) (hk : n = 42 ∨ n = 43) (i : Fin n)
    (hl : -(4*Box.S) ≤ (angleBox n i.val).lo) (hu : (angleBox n i.val).hi ≤ 4*Box.S) :
    (coeff n i.val).Holds (target a i) := by
  have ht := angle_correct hc i
  have low := (Box.val_mono.monotone hl).trans ht.1
  have high := ht.2.trans (Box.val_mono.monotone hu)
  have hf : Box.val (4*Box.S) = 4 := by norm_num [Box.val,Box.S]
  rw [Box.val_neg,hf] at low
  rw [hf] at high
  exact (seed_correct hc hk i).mul (rotation_correct ht (abs_le.mpr ⟨low,high⟩))

end WeightedHilbert.Bearing.Band.Check
