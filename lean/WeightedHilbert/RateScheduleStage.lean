import WeightedHilbert.RateBase

/-!
# Repeating a quantitative insertion at one scale

Section 11.5. We can stop before the prescribed number of rounds
as soon as the exterior integral is small. Before that happens, a
lower bound for the total change uses the smaller endpoint value of
the exterior integral. The error bound telescopes in the same change.
-/
noncomputable section
namespace WeightedHilbert.Rate.Schedule
open Insertion (State)

variable {a μ C : ℝ} {k m : ℕ} {up : Bool} {X Y Z : State}

def Finished (m : ℕ) (X : State) : Prop := X.V ≤ wt X / (R m)^4

def Available (a μ C : ℝ) (k m : ℕ) : Prop :=
  ∀ (up : Bool) (X : State), 0 < wt X → wt X / (R m)^4 < X.V →
    ∃ Y : State, Step a μ C k m up X Y

lemma exterior_nn (X : State) : 0 ≤ X.V := exterior_nonneg _ _ X.family.nn

lemma exterior_upper (X : State) : X.V ≤ 2 * wt X :=
  exterior_le X.family.adm X.family.nn

lemma size_nn (X : State) : 0 ≤ size X := Nat.cast_nonneg _

def change (up : Bool) (X Y : State) : ℝ :=
  if up then Y.V - X.V else X.V - Y.V

def base (up : Bool) (X Y : State) : ℝ :=
  if up then X.V else Y.V

lemma change_add (up : Bool) (X Y Z : State) :
    change up X Z = change up X Y + change up Y Z := by
  cases up <;> simp [change]

lemma base_nn (up : Bool) (X Y : State) : 0 ≤ base up X Y := by
  cases up <;> exact exterior_nn _

lemma base_le (h : 0 ≤ change up X Y) (h' : 0 ≤ change up Y Z) :
    base up X Z ≤ base up X Y ∧ base up X Z ≤ Y.V := by
  cases up <;> simp only [base,change,if_false,if_true,Bool.false_eq_true,sub_nonneg] at *
  · exact ⟨h',h'⟩
  · exact ⟨le_rfl,h⟩

lemma exp_count (m : ℕ) : (R m)^100 ≤ Real.exp (100 * (m:ℝ)) := by
  have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (pow_le_pow_left₀ (R_pos m).le (pow_le_pow_left₀ (by norm_num) h2 m) 100).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
  norm_num

lemma step_estimates (hc : 1 ≤ C) (hk : 0 < k) (h : Step a μ C k m up X Y) :
    wt X ≤ wt Y ∧ 0 ≤ change up X Y ∧ gain k * X.V ≤ C^2 * change up X Y ∧
    deficit a μ Y - deficit a μ X ≤ C^2 / (R k)^4 * change up X Y := by
  have hc' := zero_lt_one.trans_le hc
  have hd : 0 ≤ wt Y - wt X :=
    nonneg_of_mul_nonneg_right
      ((mul_nonneg (gain_pos hk).le (exterior_nn X)).trans h.lower) hc'
  have he : wt Y - wt X ≤ C * change up X Y := by
    cases up
    · exact h.fall rfl
    · exact h.rise rfl
  refine ⟨sub_nonneg.mp hd,nonneg_of_mul_nonneg_right (hd.trans he) hc',?_,?_⟩
  · rw [sq,mul_assoc]
    exact h.lower.trans (mul_le_mul_of_nonneg_left he hc'.le)
  · have hR := R_pos k
    refine h.cost.trans ((mul_le_mul_of_nonneg_left he
      (show 0 ≤ C / (R k)^4 by positivity)).trans_eq ?_)
    ring

structure Run (a μ C : ℝ) (k m : ℕ) (up : Bool) (X Y : State) (n : ℕ) : Prop where
  weight : wt X ≤ wt Y
  mono : 0 ≤ change up X Y
  cost : deficit a μ Y - deficit a μ X ≤ C^2 / (R k)^4 * change up X Y
  count : size Y ≤ Real.exp (100 * (m:ℝ) * n) * size X
  progress : Finished m Y ∨ (n:ℝ) * gain k * base up X Y ≤ C^2 * change up X Y

lemma Run.done {n : ℕ} (h : Run a μ C k m up X Y n) (hd : Finished m Y) :
    Run a μ C k m up X Y (n+1) := by
  refine ⟨h.weight,h.mono,h.cost,h.count.trans ?_,Or.inl hd⟩
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (size_nn X)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ n) (by positivity)

lemma Run.advance {n : ℕ} (hc : 1 ≤ C) (hk : 0 < k)
    (h : Run a μ C k m up X Y n) (hd : ¬Finished m Y)
    (hs : Step a μ C k m up Y Z) : Run a μ C k m up X Z (n+1) := by
  obtain ⟨hw,hm,hg,he⟩ := step_estimates hc hk hs
  refine ⟨h.weight.trans hw,?_,?_,?_,Or.inr ?_⟩
  · rw [change_add up X Y Z]
    exact add_nonneg h.mono hm
  · rw [change_add up X Y Z,mul_add]
    linarith only [h.cost,he]
  · refine hs.count.trans ?_
    refine (mul_le_mul (exp_count m) h.count (size_nn Y) (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc,← Real.exp_add,Nat.cast_add,Nat.cast_one]
    congr 2
    ring
  · obtain ⟨h1,h2⟩ := base_le h.mono hm
    have h3 := (mul_le_mul_of_nonneg_left h1
      (mul_nonneg (Nat.cast_nonneg n) (gain_pos hk).le)).trans (h.progress.resolve_left hd)
    have h4 := (mul_le_mul_of_nonneg_left h2 (gain_pos hk).le).trans hg
    rw [change_add up X Y Z,mul_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_mul]
    exact add_le_add h3 h4

/-- After at most n rounds the exterior has either reached the stopping
threshold or changed by at least n times the guaranteed increment
computed at the smaller endpoint. -/
theorem run (hc : 1 ≤ C) (hk : 0 < k) (hs : Available a μ C k m) (up : Bool)
    (X : State) (hx : 0 < wt X) (n : ℕ) :
    ∃ Y : State, Run a μ C k m up X Y n := by
  induction n with
  | zero =>
    refine ⟨X,le_rfl,?_,?_,?_,Or.inr ?_⟩ <;> simp [change]
  | succ n ih =>
    obtain ⟨Y,h⟩ := ih
    by_cases hd : Finished m Y
    · exact ⟨Y,h.done hd⟩
    obtain ⟨Z,hz⟩ := hs up Y (hx.trans_le h.weight) (lt_of_not_ge hd)
    exact ⟨Z,h.advance hc hk hd hz⟩

end WeightedHilbert.Rate.Schedule
