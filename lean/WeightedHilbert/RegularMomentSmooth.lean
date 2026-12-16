import WeightedHilbert.RegularMomentLater

/-!
# The two formulas for the smooth part of a regular profile

Below one, separate the singular term -2 log v before differentiating.
The resulting expression is smooth through v = 0. Derivative estimates
on open cells suffice for the integral bounds.
-/
noncomputable section
namespace WeightedHilbert.RegularMoment

def smooth (small : Bool) (v m b : ℝ) : ℝ :=
  if small then Real.log (v^2 + m / b) else Real.log (1 + m / (b*v^2))

def slope (small : Bool) (v m b g : ℝ) : ℝ :=
  if small then
    let u := m / b
    (2*v - u*(g/b)) / (v^2 + u)
  else
    let u := m / (b*v^2)
    (-(u / (1+u)) * (2/v + g/b))

def second (small : Bool) (v m b g h : ℝ) : ℝ :=
  let z := g/b
  if small then
    let u := m/b
    let w := v^2 + u
    let d := (2*v - u*z) / w
    (2 + u*(2*z*z - h/b)) / w - d*d
  else
    let u := m / (b*v^2)
    let t := u / (1+u)
    let d := 2/v + z
    t * (2/(v^2) + z*z - h/b + (1-t)*d*d)

def singular (small : Bool) (v : ℝ) : ℝ := if small then -2 * Real.log v else 0

theorem K_split {n s : ℕ} {m : Fin n → ℝ} (hm : ∀ j, 0 < m j) (i : Fin n)
    {v : ℝ} (ho : InOrder n s v) (small : Bool) :
    Regular.K m i v = singular small v + smooth small v (m i) (base m i s v) := by
  rw [K_formula m i ho]
  have hv := ho.1
  have hb := base_pos hm i s v
  have hp := hm i
  cases small
  · simp [singular, smooth]
  · simp only [singular, smooth, if_true]
    rw [show 1 + m i / (base m i s v * v^2) = (v^2 + m i/base m i s v) / v^2 by
      field_simp, Real.log_div (by positivity) (by positivity), Real.log_pow]
    norm_num
    ring

variable {b g : ℝ → ℝ} {v m h : ℝ}

private theorem quotient_deriv (hb : 0 < b v) (db : HasDerivAt b (g v) v)
    (dg : HasDerivAt g h v) :
    HasDerivAt (fun x => g x / b x) (h / b v - (g v / b v)*(g v / b v)) v := by
  refine (dg.div db hb.ne').congr_deriv ?_
  field_simp

private theorem near_deriv (hb : 0 < b v) (db : HasDerivAt b (g v) v) (m : ℝ) :
    HasDerivAt (fun x => m/b x) (-(m/b v)*(g v/b v)) v := by
  refine ((hasDerivAt_const v m).div db hb.ne').congr_deriv ?_
  field_simp
  ring

private theorem far_deriv (hv : 0 < v) (hb : 0 < b v)
    (db : HasDerivAt b (g v) v) (m : ℝ) :
    HasDerivAt (fun x => m/(b x*x^2)) (-(m/(b v*v^2))*(2/v+g v/b v)) v := by
  have ds : HasDerivAt (fun x : ℝ => x^2) (2*v) v := by
    simpa using (hasDerivAt_id' v).pow 2
  refine ((hasDerivAt_const v m).div (db.mul ds) (by dsimp; positivity)).congr_deriv ?_
  dsimp
  field_simp
  ring

private theorem square_deriv (v : ℝ) :
    HasDerivAt (fun x : ℝ => x^2) (2*v) v := by
  simpa using (hasDerivAt_id' v).pow 2

theorem smooth_deriv (small : Bool) (hv : 0 < v) (hm : 0 < m)
    (hb : 0 < b v) (db : HasDerivAt b (g v) v) :
    HasDerivAt (fun x => smooth small x m (b x)) (slope small v m (b v) (g v)) v := by
  cases small
  · have hu := far_deriv hv hb db m
    simp only [smooth, slope, Bool.false_eq_true, if_false]
    refine ((hu.const_add 1).log (by dsimp; positivity)).congr_deriv ?_
    dsimp
    ring
  · have hu := near_deriv hb db m
    simp only [smooth, slope, if_true]
    refine (((square_deriv v).add hu).log (by dsimp; positivity)).congr_deriv ?_
    dsimp
    ring

private theorem near_second (hv : 0 < v) (hm : 0 < m) (hb : 0 < b v)
    (db : HasDerivAt b (g v) v) (dg : HasDerivAt g h v) :
    HasDerivAt (fun x => slope true x m (b x) (g x)) (second true v m (b v) (g v) h) v := by
  let u : ℝ → ℝ := fun x => m / b x
  let z : ℝ → ℝ := fun x => g x / b x
  let w : ℝ → ℝ := fun x => x^2 + u x
  let d : ℝ → ℝ := fun x => 2*x - u x * z x
  have hu : HasDerivAt u (-(u v) * z v) v := near_deriv hb db m
  have hz : HasDerivAt z (h / b v - z v * z v) v := quotient_deriv hb db dg
  have hw : 0 < w v := by unfold w u; positivity
  have dw : HasDerivAt w (d v) v := by
    refine ((square_deriv v).add hu).congr_deriv ?_
    unfold d
    ring
  have dd : HasDerivAt d (2 + u v*(2*z v*z v - h/b v)) v := by
    refine (((hasDerivAt_id' v).const_mul 2).sub (hu.mul hz)).congr_deriv ?_
    ring
  exact quotient_deriv hw dw dd

private theorem far_second (hv : 0 < v) (hm : 0 < m) (hb : 0 < b v)
    (db : HasDerivAt b (g v) v) (dg : HasDerivAt g h v) :
    HasDerivAt (fun x => slope false x m (b x) (g x))
      (second false v m (b v) (g v) h) v := by
  let u : ℝ → ℝ := fun x => m / (b x*x^2)
  let z : ℝ → ℝ := fun x => g x / b x
  let t : ℝ → ℝ := fun x => u x / (1 + u x)
  let d : ℝ → ℝ := fun x => 2/x + z x
  have hu : HasDerivAt u (-(u v) * d v) v := far_deriv hv hb db m
  have hz : HasDerivAt z (h / b v - z v * z v) v := quotient_deriv hb db dg
  have hp : 0 < 1 + u v := by unfold u; positivity
  have dt : HasDerivAt t (-t v * (1-t v) * d v) v := by
    refine (hu.div (hu.const_add 1) hp.ne').congr_deriv ?_
    unfold t
    field_simp
    ring
  have dv : HasDerivAt (fun x : ℝ => 2/x) (-(2/v^2)) v := by
    refine ((hasDerivAt_const v 2).div (hasDerivAt_id' v) hv.ne').congr_deriv ?_
    ring
  have dd : HasDerivAt d (-(2/v^2)+(h/b v-z v*z v)) v := dv.add hz
  refine (dt.neg.mul dd).congr_deriv ?_
  change _ = t v * (2/(v^2) + z v*z v - h/b v + (1-t v)*d v*d v)
  rw [Pi.neg_apply]
  ring

theorem slope_derivative (small : Bool) (hv : 0 < v) (hm : 0 < m) (hb : 0 < b v)
    (db : HasDerivAt b (g v) v) (dg : HasDerivAt g h v) :
    HasDerivAt (fun x => slope small x m (b x) (g x))
      (second small v m (b v) (g v) h) v := by
  cases small
  · exact far_second hv hm hb db dg
  · exact near_second hv hm hb db dg

end WeightedHilbert.RegularMoment
