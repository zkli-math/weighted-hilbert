import WeightedHilbert.BearingLoss
/-!
# Comparing two prices in the signed integral

The distance to the farther of the two sites has an integrable inverse
square on each half-line. The nearer site pays for the other factor.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Bearing

private lemma scalar {d b t : ℝ} (hd : 0 < d) (hb : d ≤ b)
    (_ht : 0 ≤ t) (hs : t ≤ 1) (L : ℝ) :
    t*|L|/(d*b) ≤ 2*remainder L/d^2 + t^2/b^2 := by
  have hp := hd.trans_le hb
  have h := mul_le_mul_of_nonneg_right hs hd.le
  have h₁ := mul_le_mul_of_nonneg_right (le_trans h ((one_mul _).le.trans hb))
    (mul_nonneg (remainder_nonneg L) hp.le)
  have h₂ := mul_le_mul_of_nonneg_right (remainder_bound L) (sq_nonneg b)
  have h₃ := sq_nonneg (2*t*d - b*(|L| - remainder L))
  field_simp
  linarith only [h₁,h₂,h₃]

private lemma side {d b t W m g : ℝ} (hd : 0 < d) (hb : d ≤ b)
    (ht : 0 ≤ t) (hs : t ≤ 1) (hw : 0 ≤ W) (hg : 0 ≤ g)
    (hm : W*g ≤ 2000*m) (L : ℝ) :
    t*W*(g/(d*b)*|L|) ≤ 4000 * (m/d^2*remainder L) + t^2*W*(g/b^2) := by
  calc
    _ = W*g * (t*|L|/(d*b)) := by ring
    _ ≤ W*g * (2*remainder L/d^2 + t^2/b^2) :=
      mul_le_mul_of_nonneg_left (scalar hd hb ht hs L) (mul_nonneg hw hg)
    _ = W*g*(2*remainder L/d^2) + t^2*W*(g/b^2) := by ring
    _ ≤ 2000*m*(2*remainder L/d^2) + t^2*W*(g/b^2) := by
      gcongr
      exact div_nonneg (mul_nonneg (by norm_num) (remainder_nonneg L)) (sq_nonneg d)
    _ = _ := by ring

def tails (p q : ℝ) (z : ℝ) :=
  (Iic ((p+q)/2)).indicator (fun w => (q-p)/(w-q)^2) z +
  (Ici ((p+q)/2)).indicator (fun w => (q-p)/(w-p)^2) z

lemma tails_integral {p q : ℝ} (h : p < q) :
    Integrable (tails p q) ∧ (∫ z, tails p q z) = 4 := by
  have h₁ : (p+q)/2 < q := by linarith
  have h₂ : p < (p+q)/2 := by linarith
  obtain ⟨hl,vl⟩ := left_pole h₁ (q-p)
  obtain ⟨hr,vr⟩ := right_pole h₂ (q-p)
  have il := (integrable_indicator_iff measurableSet_Iic).mpr hl
  have ir := (integrable_indicator_iff measurableSet_Ici).mpr hr
  refine ⟨il.add ir,?_⟩
  unfold tails
  rw [integral_add il ir,integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ici,vl,vr]
  rw [show q-(p+q)/2 = (q-p)/2 by ring,show (p+q)/2-p = (q-p)/2 by ring]
  field_simp [sub_ne_zero.mpr h.ne']
  norm_num

variable {p q z : ℝ}

private lemma abs_kernel (h : p < q) (hp : z ≠ p) (hq : z ≠ q) :
    |kernel p q z| = (q-p)/(|z-p| * |z-q|) := by
  have hf : kernel p q z = (q-p)/((z-p)*(z-q)) := by
    unfold kernel
    field_simp [sub_ne_zero.mpr hp, sub_ne_zero.mpr hq]
    ring
  rw [hf,abs_div,abs_mul,abs_of_pos (sub_pos.mpr h)]

private lemma tail_left (h : p < q) (he : z < (p+q)/2) :
    (q-p)/(z-q)^2 ≤ tails p q z := by
  rw [tails,indicator_of_mem (show z ∈ Iic ((p+q)/2) from he.le)]
  exact le_add_of_nonneg_right
    (indicator_nonneg (fun _ _ => div_nonneg (sub_nonneg.mpr h.le) (sq_nonneg _)) _)

private lemma tail_right (h : p < q) (he : ¬z < (p+q)/2) :
    (q-p)/(z-p)^2 ≤ tails p q z := by
  rw [tails,indicator_of_mem (show z ∈ Ici ((p+q)/2) from le_of_not_gt he)]
  exact le_add_of_nonneg_left
    (indicator_nonneg (fun _ _ => div_nonneg (sub_nonneg.mpr h.le) (sq_nonneg _)) _)

theorem pointwise {t W m n : ℝ} (h : p < q) (hp : z ≠ p) (hq : z ≠ q)
    (ht : 0 ≤ t) (hs : t ≤ 1) (hw : 0 ≤ W) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hi : W*(q-p) ≤ 2000*m) (hj : W*(q-p) ≤ 2000*n) (f g a b : ℝ → ℝ) :
    t*W*|weighted p q f g z - weighted p q a b z| ≤
      4000 * (error p m f a z + error q n g b z) + t^2*W*tails p q z := by
  rw [weighted,weighted,← mul_sub,abs_mul,abs_kernel h hp hq]
  by_cases he : z < (p+q)/2
  · have hd : |z-p| ≤ |z-q| := by
      apply abs_le.mpr
      constructor <;> linarith [le_abs_self (z-q),neg_le_abs (z-q)]
    simp only [near,if_pos he]
    have hr := side (abs_pos.mpr (sub_ne_zero.mpr hp)) hd ht hs hw
      (sub_nonneg.mpr h.le) hi (f z - a z)
    rw [sq_abs,sq_abs] at hr
    exact hr.trans (add_le_add (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (error_nonneg hn g b q z)) (by norm_num))
        (mul_le_mul_of_nonneg_left (tail_left h he) (by positivity)))
  · have hd : |z-q| ≤ |z-p| := by
      apply abs_le.mpr
      constructor <;> linarith [le_abs_self (z-p),neg_le_abs (z-p)]
    simp only [near,if_neg he]
    rw [mul_comm |z-p|]
    have hr := side (abs_pos.mpr (sub_ne_zero.mpr hq)) hd ht hs hw
      (sub_nonneg.mpr h.le) hj (g z - b z)
    rw [sq_abs,sq_abs] at hr
    exact hr.trans (add_le_add (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (error_nonneg hm f a p z)) (by norm_num))
        (mul_le_mul_of_nonneg_left (tail_right h he) (by positivity)))

theorem weight_angle {t W m n : ℝ} {f g a b : ℝ → ℝ}
    (h : p < q) (ht : 0 ≤ t) (hs : t ≤ 1) (hw : 0 ≤ W) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hi : W*(q-p) ≤ 2000*m) (hj : W*(q-p) ≤ 2000*n)
    (hf : Paid p f) (hg : Paid q g) (ha : Paid p a) (hb : Paid q b)
    (h₁ : Integrable (weighted p q f g)) (h₂ : Integrable (weighted p q a b)) :
    t*W*|angle p q f g - angle p q a b| ≤
      4000 * (cost p m f a + cost q n g b) + 4*t^2*W := by
  have li := error_integrable hm hf ha
  have ri := error_integrable hn hg hb
  obtain ⟨lr,hr⟩ := tails_integral h
  have h₃ := (li.add ri).const_mul (4000:ℝ)
  have h₄ := lr.const_mul (t^2*W)
  have aux : ∀ᵐ z : ℝ, t*W*|weighted p q f g z - weighted p q a b z| ≤
      4000 * (error p m f a z + error q n g b z) + t^2*W*tails p q z := by
    filter_upwards [Phase.ae_off (fun _ : Unit => p),Phase.ae_off (fun _ : Unit => q)]
      with z hp hq
    exact pointwise h (hp ()) (hq ()) ht hs hw hm hn hi hj f g a b
  have hx := integral_mono_ae ((h₁.sub h₂).abs.const_mul (t*W)) (h₃.add h₄) aux
  simp only [Pi.add_apply,Pi.sub_apply] at hx h₃
  rw [integral_const_mul,integral_add h₃ h₄,integral_const_mul,integral_const_mul,
    integral_add li ri,hr] at hx
  unfold angle cost
  rw [← integral_sub h₁ h₂,show 4*t^2*W = t^2*W*4 by ring]
  exact (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs
    (f := fun z => weighted p q f g z - weighted p q a b z))
    (mul_nonneg ht hw)).trans hx

end WeightedHilbert.Bearing
