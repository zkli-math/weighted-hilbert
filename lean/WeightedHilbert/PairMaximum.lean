import WeightedHilbert.Pair
import WeightedHilbert.LowerBound

/-!
# The two-list lower bound is exact

At a crossing each of the two maximizing vectors gives a supporting
function of the form H + t V + B/t. Secant comparisons give opposite
signs of a² V - B. Rescaling the two vectors balances these quantities,
so that the arithmetic-geometric mean bound becomes an equality.
-/

noncomputable section
namespace WeightedHilbert.Pair
variable {n m : ℕ} {a t μ : ℝ}

def defect (a : ℝ) (u : Fin n → ℂ) : ℝ := a^2 * diag n u - B u

lemma defect_sign (u : Fin n → ℂ) (ha : 0 < a) (ht : 0 < t)
    (h : model n t u < model n a u) : 0 < (a-t)*defect a u := by
  have h₁ : (a-t)*defect a u =
      a*t*(model n a u-model n t u) + a*(a-t)^2 * diag n u := by
    rw [defect,expand,expand]
    field_simp
    ring
  rw [h₁]
  exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (sub_pos.mpr h))
    (mul_nonneg (by positivity) (diag_nonneg _))

lemma at_anchor (h : Crossing a μ) (u : Fin n → ℂ) (hu : W u = 1)
    (he : model n a u = μ) (ht : 0 < t) (hp : Pencil.Strict n t (31581133/10^7)) :
    0 < (a-t)*defect a u := by
  have hn : u ≠ 0 := by rintro rfl; simp [W,mass] at hu
  have hl := hp u hn
  change model n t u < _ * W u at hl
  rw [hu,mul_one] at hl
  exact defect_sign u h.pos ht
    (hl.trans ((show (31581133:ℝ)/10^7 < Pencil.L by norm_num [Pencil.L]).trans
      (h.digits.1.trans_eq he.symm)))

lemma rescale (u : Fin n → ℂ) (hu : W u = 1) (he : model n a u = μ)
    {r : ℝ} (hr : 0 < r) :
    ∃ z : Fin n → ℂ, W z = r ∧ model n a z = r*μ ∧ defect a z = r * defect a u := by
  let w : ℂ := Real.sqrt r
  have hw : Complex.normSq w = r := by simp [w, ← sq, Real.sq_sqrt hr.le]
  refine ⟨fun i => w*u i, ?_, by rw [model_mul,hw,he], ?_⟩
  · simp only [W,mass_mul,← Finset.mul_sum,hw]
    exact (congrArg (r * ·) hu).trans (mul_one _)
  · have hd : diag n (fun i => w*u i) = r*diag n u := by
      unfold diag
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mass_mul,hw]; ring
    rw [defect,defect,hd,B,B,← Finset.mul_sum,Complex.normSq_mul,hw]
    ring

lemma balanced (u : Fin n → ℂ) (v : Fin m → ℂ) (ha : 0 < a)
    (h : defect a u + defect a v = 0) :
    numerator u v = model n a u + model m a v := by
  have hs : B u + B v = a^2*(diag n u+diag m v) := by
    unfold defect at h
    linarith only [h]
  have he : (diag n u+diag m v)*(a^2*(diag n u+diag m v)) =
      (a*(diag n u+diag m v))^2 := by ring
  rw [numerator,sum_models,hs,he,Real.sqrt_sq
    (mul_nonneg ha.le (add_nonneg (diag_nonneg _) (diag_nonneg _)))]
  field_simp
  ring

theorem realizes (h : Crossing a μ) :
    ∃ (u : Fin 42 → ℂ) (v : Fin 43 → ℂ), 0 < W u ∧ 0 < W v ∧ value u v = μ := by
  obtain ⟨u,hu,eu,_⟩ := curve_attained (by decide : 0 < 42) a
  obtain ⟨v,hv,ev,_⟩ := curve_attained (by decide : 0 < 43) a
  have up := at_anchor h u hu (eu.symm.trans h.left) (by norm_num) Pencil.anchor42
  have vp := at_anchor h v hv (ev.symm.trans h.right) (by norm_num) Pencil.anchor43
  have hloc := abs_lt.mp h.location
  unfold Pencil.c at hloc
  have du := pos_of_mul_pos_right up (by linarith : 0 ≤ a-964/1000)
  have dv : 0 < -defect a v :=
    pos_of_mul_pos_right (by rw [neg_mul_neg]; exact vp)
      (by linarith : 0 ≤ -(a-965/1000))
  obtain ⟨x,hx,ex,dx⟩ := rescale u hu (eu.symm.trans h.left) dv
  obtain ⟨y,hy,ey,dy⟩ := rescale v hv (ev.symm.trans h.right) du
  refine ⟨x,y,dv.trans_eq hx.symm,du.trans_eq hy.symm,?_⟩
  have eq : defect a x + defect a y = 0 := by rw [dx,dy]; ring
  rw [value,balanced x y h.pos eq,ex,ey,hx,hy,
    div_eq_iff (add_pos dv du).ne']
  ring

/-- An equality of two finite extremal problems. No long evaluation is used. -/
theorem maximum :
    IsGreatest {z : ℝ | ∃ (u : Fin 42 → ℂ) (v : Fin 43 → ℂ),
      0 < W u + W v ∧ value u v = z} answer := by
  obtain ⟨a,h⟩ := crossing_exists
  obtain ⟨u,v,hu,hv,he⟩ := realizes h
  refine ⟨⟨u,v,add_pos hu hv,he⟩,?_⟩
  rintro z ⟨x,y,hp,rfl⟩
  apply (div_le_iff₀ hp).mpr
  rw [mul_add]
  have hb := envelope_bound_iff.mp h.at_min.le
  exact (le_models x y h.pos).trans (add_le_add (hb.1 x) (hb.2 y))

end WeightedHilbert.Pair
