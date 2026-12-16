import WeightedHilbert.ProfileVisits

/-!
# Probabilities for the comparison with the model weights
-/
noncomputable section
open Set Finset
namespace WeightedHilbert.Profile
open Strings Stopping Regular

variable {n : ℕ} {i j : Fin n} {m : Fin n → ℝ} {v w : ℝ}

lemma visit_log {d b : ℝ} (hd : 0 < d) (hb : 0 < b) :
    Real.exp (-Real.log (1+d/b)) = b/(b+d) ∧
    Real.exp (-F (Real.log (1+d/b))) = d/(b+d) := by
  have hp := Real.log_pos (show 1 < 1+d/b by linarith [div_pos hd hb])
  have h₁ : Real.exp (-Real.log (1+d/b)) = b/(b+d) := by
    rw [Real.exp_neg,Real.exp_log (by positivity)]
    field_simp
  refine ⟨h₁,?_⟩
  rw [exp_neg_F hp,h₁]
  field_simp
  ring

theorem visit_one (hm : MassRange m) (hij : i.val+1 = j.val)
    (hv : v ∈ Icc (1/4 : ℝ) (1/3)) :
    let A := rest m i v
    let d := m i/v^2
    Real.exp (-K m i v) = A/(A+d) ∧ Real.exp (-F (K m i v)) = d/(A+d) := by
  have ha : 0 < rest m i v := lt_of_lt_of_le zero_lt_one (rest_low hm i v)
  have hp : 0 < v := by linarith only [hv.1]
  have he : K m i v = Real.log (1+(m i/v^2)/(rest m i v)) := by
    rw [K_at _ _ hp,passLog,(grid_pair hij hv).sum_later]
    rw [pole,add_sub_cancel_left]; rfl
  rw [he]
  exact visit_log (div_pos (hm.pos i) (by positivity)) ha

theorem visit_two (hm : MassRange m) (hr : ∀ i, m i.rev = m i)
    (hij : i.val+1 = j.val) (hw : 1-w ∈ Icc (1/4 : ℝ) (1/3)) :
    Real.exp (-F (K m j.rev w)) = (m j/w^2)/rest m i (1-w) := by
  let z := grid n i + (1-w)
  have hg : grid n j = grid n i+1 := by simp [grid,← hij]
  have he : grid n j-z = w := by dsimp [z]; linarith
  have hw' : 0 < w := by linarith only [hw.2]
  have hlt : z < grid n j := sub_pos.mp (he.symm ▸ hw' : 0 < grid n j-z)
  have hk := exponent_passLog hr 0 j z hlt.ne
  rw [exponent,if_neg hlt.not_gt,if_pos hlt,he,div_one,k_one,passLog] at hk
  let f := fun k => pole (grid n) m k z
  let d := fun k => |z-grid n k|
  have hl : 0 < 1 + later univ d f j := by
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (later_nonneg _ _ (fun k => div_nonneg (hm.pos k).le (sq_nonneg _)) j)
  have hj : f j = m j/w^2 := by
    dsimp [f,pole]
    rw [sub_sq_comm,he]
  have hj' : 0 < f j := hj.symm ▸ div_pos (hm.pos j) (sq_pos_of_pos hw')
  have hs : 1 + later univ d f j + f j = rest m i (1-w) := by
    rw [add_assoc,add_comm _ (f j)]
    exact congrArg (1+·) ((grid_pair hij hw).sum_except f)
  rw [hk,(visit_log hj' hl).2,hs,hj]

theorem probabilities (hm : MassRange m) (hr : ∀ i, m i.rev = m i)
    (hij : i.val+1 = j.val) {p q t δ : ℝ} (h : Tilt p q t δ) :
    let v := t/p
    let w := (1-t)/q
    let A := rest m i v
    let B := rest m i (1-w)
    let d := m i/v^2
    let e := m j/w^2
    Real.exp (-F (K m i v)) = d/(A+d) ∧
    Real.exp (-(F (K m j.rev w)+K m i v)) = A/(A+d)*(e/B) := by
  have hv : t/p ∈ Icc (1/4 : ℝ) (1/3) := ⟨by linarith only [h.v.1], h.v.2⟩
  have hw : 1-(1-t)/q ∈ Icc (1/4 : ℝ) (1/3) :=
    ⟨by linarith only [h.w.2], by linarith only [h.w.1]⟩
  obtain ⟨ha,hb⟩ := visit_one hm hij hv
  refine ⟨hb,?_⟩
  rw [neg_add,Real.exp_add,ha,visit_two hm hr hij hw,mul_comm]

end WeightedHilbert.Profile
