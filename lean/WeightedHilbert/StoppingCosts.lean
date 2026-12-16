import WeightedHilbert.StoppingAffine

/-!
# Contributions to a single logarithmic cost

The variable z is the site being visited, o the starting site, and x
the point of integration. Section 6.2 uses both rays at z even when z
is to the right of o.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Stopping

def exponent (r l : Ray) (p q z b x : ℝ) : ℝ :=
  if z < x then k r p ((x-z)/b)
  else if x < z then k l q ((z-x)/b)
  else 0

def stopCost (r l : Ray) (p q z b x : ℝ) : ℝ :=
  F (exponent r l p q z b x) / (x-z)^2

def passCost (r l : Ray) (p q z b o x : ℝ) : ℝ :=
  (if |x-z| < |x-o| then exponent r l p q z b x else 0) / (x-o)^2

variable {r l : Ray} {p q z b o x : ℝ}

lemma exponent_pos (hr : Good r p) (hl : Good l q) (hb : 0 < b)
    (hx : x ≠ z) : 0 < exponent r l p q z b x := by
  rcases lt_or_gt_of_ne hx with h|h
  · rw [exponent, if_neg (not_lt.mpr h.le), if_pos h]
    exact hl.k_pos _ (div_pos (sub_pos.mpr h) hb)
  · rw [exponent, if_pos h]
    exact hr.k_pos _ (div_pos (sub_pos.mpr h) hb)

lemma exponent_right (r l : Ray) (p q z : ℝ) (hb : 0 < b) {v : ℝ} (hv : 0 < v) :
    exponent r l p q z b (z+b*v) = k r p v := by
  rw [exponent, if_pos (lt_add_of_pos_right z (mul_pos hb hv)), add_sub_cancel_left,
    mul_div_cancel_left₀ _ hb.ne']

lemma exponent_left (r l : Ray) (p q z : ℝ) (hb : 0 < b) {v : ℝ} (hv : 0 < v) :
    exponent r l p q z b (z-b*v) = k l q v := by
  have h := sub_lt_self z (mul_pos hb hv)
  rw [exponent, if_neg (not_lt.mpr h.le), if_pos h, sub_sub_cancel,
    mul_div_cancel_left₀ _ hb.ne']

lemma exponent_reflect (r l : Ray) (p q z b x : ℝ) :
    exponent r l p q z b (-x) = exponent l r q p (-z) b x := by
  unfold exponent
  rcases lt_trichotomy (-x) z with h|h|h
  · rw [if_neg (not_lt.mpr h.le), if_pos h, if_pos (by linarith : -z < x)]
    rw [show z - -x = x - -z by ring]
  · subst z
    simp
  · rw [if_pos h, if_neg (by linarith : ¬ -z < x), if_pos (by linarith : x < -z)]
    rw [show -x - z = -z - x by ring]

lemma stop_integral (hr : Good r p) (hl : Good l q) (z : ℝ) (hb : 0 < b) :
    Integrable (stopCost r l p q z b) ∧
    (∫ x, stopCost r l p q z b x) = (A r p + A l q) / b := by
  have hright (v : ℝ) (hv : 0 < v) :
      stopCost r l p q z b (z+b*v) = F (k r p v) / v^2 / b^2 := by
    rw [stopCost, exponent_right _ _ _ _ _ hb hv, add_sub_cancel_left, mul_pow,
      div_div, mul_comm (b^2)]
  have hleft (v : ℝ) (hv : 0 < v) :
      stopCost r l p q z b (z-b*v) =
        (Ioi (0:ℝ)).indicator (fun u => F (k l q u) / u^2 / b^2) v := by
    rw [indicator_of_mem (show v ∈ Ioi 0 from hv)]
    rw [stopCost, exponent_left _ _ _ _ _ hb hv, sub_right_comm, sub_self, zero_sub,
      neg_sq, mul_pow, div_div, mul_comm (b^2)]
  have hzero : stopCost r l p q z b z = 0 := by simp [stopCost]
  obtain ⟨hi, he⟩ := split_integral measurableSet_Ioi (Subset.refl (Ioi 0)) hb hzero
    (hr.A_int.div_const (b^2)) (hl.A_int.div_const (b^2)) hright hleft
  refine ⟨hi, ?_⟩
  rw [he, integral_div, integral_div]
  unfold A
  field_simp

/-- In backward coordinates the event of visiting z before o has
a moving upper endpoint 1/(2y), with y=b/(z-o). -/
lemma before_left (ho : o < z) (hb : 0 < b) {v : ℝ} (hv : 0 < v) :
    |z-b*v-z| < |z-b*v-o| ↔ v < 1 / (2*(b/(z-o))) := by
  have hd := sub_pos.mpr ho
  rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos (mul_pos hb hv), lt_abs]
  rw [lt_div_iff₀ (by positivity : 0 < 2 * (b / (z-o)))]
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hd]
  constructor
  · rintro (h|h) <;> linarith
  · intro h
    left
    linarith

lemma pass_right (r l : Ray) (p q : ℝ) (ho : o < z) (hb : 0 < b)
    {v : ℝ} (hv : 0 < v) :
    passCost r l p q z b o (z+b*v) =
      k r p v / (1+b/(z-o)*v)^2 / (z-o)^2 := by
  have hbefore : |z+b*v-z| < |z+b*v-o| := by
    have h := mul_pos hb hv
    rw [add_sub_cancel_left, abs_of_pos h, abs_of_pos (by linarith : 0 < z+b*v-o)]
    linarith
  rw [passCost, if_pos hbefore, exponent_right _ _ _ _ _ hb hv, div_div,
    ← mul_pow]
  congr 2
  have hd := sub_pos.mpr ho
  field_simp
  ring

lemma pass_left (r l : Ray) (p q : ℝ) (ho : o < z) (hb : 0 < b)
    {v : ℝ} (hv : 0 < v) :
    passCost r l p q z b o (z-b*v) =
      (Ioo (0:ℝ) (1 / (2*(b/(z-o))))).indicator
        (fun a => k l q a / (1-b/(z-o)*a)^2 / (z-o)^2) v := by
  unfold passCost
  by_cases h : v < 1 / (2*(b/(z-o)))
  · rw [if_pos ((before_left ho hb hv).mpr h), exponent_left _ _ _ _ _ hb hv,
      indicator_of_mem (show v ∈ Ioo (0:ℝ) (1 / (2*(b/(z-o)))) from ⟨hv,h⟩)]
    rw [div_div, ← mul_pow]
    congr 2
    have hd := sub_pos.mpr ho
    field_simp
    ring
  · rw [if_neg (mt (before_left ho hb hv).mp h), zero_div,
      indicator_of_notMem (show v ∉ Ioo (0:ℝ) (1 / (2*(b/(z-o)))) from fun h' => h h'.2)]

lemma pass_integral_right (hr : Good r p) (hl : Good l q) (ho : o < z) (hb : 0 < b) :
    Integrable (passCost r l p q z b o) ∧
    (∫ x, passCost r l p q z b o x) = passing r l (b/(z-o)) p q / (z-o) := by
  have hd := sub_pos.mpr ho
  have hy := div_pos hb hd
  have hzero : passCost r l p q z b o z = 0 := by simp [passCost, exponent]
  obtain ⟨hi, he⟩ := split_integral measurableSet_Ioo Ioo_subset_Ioi_self hb hzero
    ((forward_int hr.k_int hy.le).div_const ((z-o)^2))
    ((backward_int hl.k_int hy).div_const ((z-o)^2))
    (fun _ h => pass_right _ _ _ _ ho hb h) (fun _ h => pass_left _ _ _ _ ho hb h)
  refine ⟨hi, ?_⟩
  rw [he, integral_div, integral_div]
  unfold passing forward backward
  rw [← add_div, ← mul_div_assoc, div_mul_eq_mul_div, div_div, sq (z-o)]

lemma pass_integral_left (hr : Good r p) (hl : Good l q) (ho : z < o) (hb : 0 < b) :
    Integrable (passCost r l p q z b o) ∧
    (∫ x, passCost r l p q z b o x) = passing l r (b/(o-z)) q p / (o-z) := by
  have he (x : ℝ) : passCost r l p q z b o (-x) = passCost l r q p (-z) b (-o) x := by
    rw [passCost, passCost, exponent_reflect, show -x-z= -(x - -z) by ring,
      show -x-o= -(x - -o) by ring, abs_neg, abs_neg, neg_sq]
  have h := pass_integral_right hl hr (neg_lt_neg ho) hb
  obtain ⟨hi, heq⟩ := reflect_integral he h.1
  refine ⟨hi, heq.trans ?_⟩
  simpa only [neg_sub_neg] using h.2

end WeightedHilbert.Stopping
