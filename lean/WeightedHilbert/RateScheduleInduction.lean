import WeightedHilbert.RateScheduleCount

/-!
# Accumulated losses in the two parts of the schedule

In each completed stage the exterior changes by a factor of at least
32, while doubling the scale changes the fourth power by a factor of
16. The factor of two left over pays for the loss in this stage.
An early stop can be handled at any time in either direction.
-/
noncomputable section
namespace WeightedHilbert.Rate.Schedule
open Insertion (State)

variable {a μ C A : ℝ} {j k m : ℕ} {X Y Z : State}

lemma R_one (k : ℕ) : 1 ≤ R k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

lemma card_comp {r s t : ℝ} (hxy : size Y ≤ Real.exp r * size X)
    (hyz : size Z ≤ Real.exp s * size Y) (hrt : r+s ≤ t) :
    size Z ≤ Real.exp t * size X := by
  refine hyz.trans ((mul_le_mul_of_nonneg_left hxy (Real.exp_pos s).le).trans ?_)
  rw [← mul_assoc,← Real.exp_add,add_comm s]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hrt) (size_nn X)

lemma card_mono {s t : ℝ} (h : size Y ≤ Real.exp s * size X) (hst : s ≤ t) :
    size Y ≤ Real.exp t * size X :=
  h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hst) (size_nn X))

lemma card_refl {s : ℝ} (hs : 0 ≤ s) (X : State) : size X ≤ Real.exp s * size X :=
  le_mul_of_one_le_left (size_nn X) (Real.one_le_exp hs)

/-- The same numerical inequality controls an ascending step and the
cost of recursion in a descending step. -/
lemma absorb {v w : ℝ} (hA : 2*C^2 ≤ A) (hw : 0 ≤ w) (hv : 32*v ≤ w) (k : ℕ) :
    A / (R k)^4 * v + C^2 / (R (k+1))^4 * w ≤ A / (R (k+1))^4 * w := by
  have ha : 0 ≤ A := (by positivity : 0 ≤ 2*C^2).trans hA
  have h₁ := mul_le_mul_of_nonneg_left hv ha
  have h₂ := mul_le_mul_of_nonneg_right hA hw
  have hr := R_pos k
  rw [R_next]
  field_simp
  linarith only [h₁,h₂]

lemma Stage.growth (h : Stage a μ C (k+1) m true X Y)
    (hA : 2*C^2 ≤ A) (hx : deficit a μ X ≤ A / (R k)^4 * X.V) :
    (Finished m Y ∧ deficit a μ Y ≤ A * Y.V) ∨
    deficit a μ Y ≤ A / (R (k+1))^4 * Y.V := by
  have ha : 0 ≤ A := (by positivity : 0 ≤ 2*C^2).trans hA
  have he : deficit a μ Y - deficit a μ X ≤ C^2 / (R (k+1))^4 * (Y.V-X.V) := h.cost
  rcases h.up with hd | hv
  · left
    refine ⟨hd,?_⟩
    have h₁ := mul_le_mul_of_nonneg_right (div_le_self ha (one_le_pow₀ (R_one k) (n:=4)))
      (exterior_nn X)
    have h₂ := mul_le_mul_of_nonneg_right
      ((div_le_self (sq_nonneg C) (one_le_pow₀ (R_one (k+1)) (n:=4))).trans
        (show C^2 ≤ A by linarith [sq_nonneg C])) (show 0 ≤ Y.V-X.V from h.mono)
    linarith only [hx,he,h₁,h₂]
  · right
    have h₁ := mul_le_mul_of_nonneg_left (sub_le_self Y.V (exterior_nn X))
      (show 0 ≤ C^2 / (R (k+1))^4 by positivity)
    have h₂ := absorb hA (exterior_nn Y) hv k
    linarith only [hx,he,h₁,h₂]

structure Plan (a μ C A : ℝ) (j m : ℕ) : Prop where
  a_nn : 0 ≤ a
  const : 1 ≤ C
  start : 2 ≤ j
  absorb : 2*C^2 ≤ A
  final : a ≤ A / (R j)^4
  available : ∀ k : ℕ, j ≤ k → k ≤ m → Available a μ C k m

lemma Plan.A_nn (h : Plan a μ C A j m) : 0 ≤ A :=
  (by positivity : 0 ≤ 2*C^2).trans h.absorb

/-- The base case at j costs no rounds. The estimate at j can be
arranged for the singleton by increasing A. -/
theorem Plan.ascend (h : Plan a μ C A j m) (hx : 0 < wt X)
    (he : deficit a μ X ≤ A / (R j)^4 * X.V)
    (hj : j ≤ k) (hk : k ≤ m) :
    ∃ Y : State, 0 < wt Y ∧ size Y ≤ Real.exp (budget C m k) * size X ∧
      ((Finished m Y ∧ deficit a μ Y ≤ A * Y.V) ∨
        deficit a μ Y ≤ A / (R k)^4 * Y.V) := by
  induction k,hj using Nat.le_induction with
  | base => exact ⟨X,hx,card_refl (budget_nn C m j) X,Or.inr he⟩
  | succ k hj ih =>
    obtain ⟨Y,hy,hcard,halt|hbound⟩ := ih (by omega)
    · exact ⟨Y,hy,card_mono hcard (budget_mono C m (h.start.trans hj)),Or.inl halt⟩
    obtain ⟨Z,hz⟩ := stage h.const (Nat.succ_pos k)
      (h.available _ (by omega) hk) true Y hy
    exact ⟨Z,hy.trans_le hz.weight,
      card_comp hcard hz.count (budget_step C m (h.start.trans hj)),
      hz.growth h.absorb hbound⟩

/-- On the way down, the eventual exterior term can be charged
to the current exterior at the current scale or to the final weight
at the target scale. -/
theorem Plan.descend (h : Plan a μ C A j m) (hx : 0 < wt X)
    (hj : j ≤ k) (hk : k ≤ m) :
    ∃ Y : State, wt X ≤ wt Y ∧ size Y ≤ Real.exp (budget C m k) * size X ∧
      deficit a μ Y + a * Y.V ≤ deficit a μ X + A / (R k)^4 * X.V +
        a / (R m)^4 * wt Y := by
  induction k,hj using Nat.le_induction generalizing X with
  | base =>
    have ha := h.a_nn
    have hb := mul_le_mul_of_nonneg_right h.final (exterior_nn X)
    refine ⟨X,le_rfl,card_refl (budget_nn C m j) X,?_⟩
    exact (add_le_add_left hb (deficit a μ X)).trans (le_add_of_nonneg_right
      (show 0 ≤ a / (R m)^4 * wt X by positivity))
  | succ k hj ih =>
    obtain ⟨Y,hy⟩ := stage h.const (Nat.succ_pos k) (h.available _ (by omega) hk) false X hx
    have hcost : deficit a μ Y - deficit a μ X ≤ C^2 / (R (k+1))^4 * X.V := by
      refine hy.cost.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact sub_le_self _ (exterior_nn Y)
    rcases hy.down with hd | hv
    · have hsmall : a * Y.V ≤ a / (R m)^4 * wt Y := by
        refine (mul_le_mul_of_nonneg_left hd h.a_nn).trans_eq ?_
        ring
      have hbig : C^2 / (R (k+1))^4 * X.V ≤ A / (R (k+1))^4 * X.V := by
        have hca : C^2 ≤ A := by linarith [h.absorb,sq_nonneg C]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hca (by positivity)) (exterior_nn X)
      have hnn := budget_nn C m (k+1)
      exact ⟨Y,hy.weight,card_mono hy.count (by linarith only [hnn]),
        by linarith only [hcost,hsmall,hbig]⟩
    · obtain ⟨Z,hw,hcard,hfinal⟩ := ih (hx.trans_le hy.weight) (by omega)
      have hstep := budget_step C m (h.start.trans hj)
      have hh := Schedule.absorb h.absorb (exterior_nn X) hv k
      exact ⟨Z,hy.weight.trans hw,
        card_comp hy.count hcard (by rw [add_comm]; exact hstep),
        by linarith only [hfinal,hcost,hh]⟩

end WeightedHilbert.Rate.Schedule
