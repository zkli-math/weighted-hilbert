import WeightedHilbert.RateScheduleStage

/-!
# Size bounds for the insertion schedule

At a fixed dyadic scale R = 2^k, at most ⌈31 C² R / k⌉ rounds
give the change by a factor of 32 or an early stop. The sum of the
round counts up to k is bounded by a fixed multiple of the last one.
-/
noncomputable section
namespace WeightedHilbert.Rate.Schedule
open Insertion (State)

variable {a μ C : ℝ} {k m : ℕ} {X Y : State}

def duration (k : ℕ) : ℝ := R k / k

def repetitions (C : ℝ) (k : ℕ) : ℕ := ⌈31 * C^2 * duration k⌉₊

/-- A bound for the logarithm of the total size multiplier through
scale k in one direction. -/
def budget (C : ℝ) (m k : ℕ) : ℝ := 12800 * C^2 * m * duration k

lemma R_next (k : ℕ) : R (k+1) = 2*R k := by rw [R,R,pow_succ,mul_comm]

lemma duration_one (hk : 0 < k) : 1 ≤ duration k := by
  rw [duration,one_le_div (by positivity : (0:ℝ) < k)]
  unfold R
  exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le

lemma repetitions_lower (C : ℝ) (hk : 0 < k) :
    31 * C^2 ≤ (repetitions C k:ℝ) * gain k := by
  have h := mul_le_mul_of_nonneg_right (Nat.le_ceil (31*C^2*duration k)) (gain_pos hk).le
  change _ ≤ (repetitions C k:ℝ) * gain k at h
  refine le_trans (le_of_eq ?_) h
  have hr := R_pos k
  unfold gain duration
  field_simp

lemma repetitions_upper (hc : 1 ≤ C) (hk : 0 < k) :
    (repetitions C k:ℝ) ≤ 32 * C^2 * duration k := by
  have h := duration_one hk
  have h' := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc (n:=2)) h
  have ht : 0 ≤ 31*C^2*duration k :=
    mul_nonneg (by positivity) (zero_le_one.trans h)
  exact (Nat.ceil_lt_add_one ht).le.trans (by linarith only [h'])

lemma budget_nn (C : ℝ) (m k : ℕ) : 0 ≤ budget C m k := by
  have hr := R_pos k
  unfold budget duration
  positivity

lemma one_stage (hc : 1 ≤ C) (hk : 0 < k) (m : ℕ) :
    100 * (m:ℝ) * repetitions C k ≤ budget C m k / 4 := by
  refine (mul_le_mul_of_nonneg_left (repetitions_upper hc hk)
    (show (0:ℝ) ≤ 100 * m by positivity)).trans_eq ?_
  unfold budget
  ring

lemma budget_step (C : ℝ) (m : ℕ) (hk : 2 ≤ k) :
    budget C m k + budget C m (k+1) / 4 ≤ budget C m (k+1) := by
  have hf : 4 * duration k ≤ 3 * duration (k+1) := by
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    have hp : (0:ℝ) < k := by linarith
    have hr := R_pos k
    rw [duration,duration,R_next,Nat.cast_add,Nat.cast_one]
    field_simp
    linarith
  have hm := mul_le_mul_of_nonneg_left hf (show 0 ≤ 12800 * C^2 * m by positivity)
  unfold budget
  linarith only [hm]

lemma budget_mono (C : ℝ) (m : ℕ) (hk : 2 ≤ k) :
    budget C m k ≤ budget C m (k+1) :=
  (le_add_of_nonneg_right (div_nonneg (budget_nn C m (k+1)) (by norm_num :
    (0:ℝ) ≤ 4))).trans (budget_step C m hk)

lemma budget_last (C : ℝ) (hm : 0 < m) :
    budget C m m = 12800 * C^2 * R m := by
  have hm' : (0:ℝ) < m := by positivity
  unfold budget duration
  field_simp

structure Stage (a μ C : ℝ) (k m : ℕ) (up : Bool) (X Y : State) : Prop where
  weight : wt X ≤ wt Y
  mono : 0 ≤ change up X Y
  cost : deficit a μ Y - deficit a μ X ≤ C^2 / (R k)^4 * change up X Y
  count : size Y ≤ Real.exp (budget C m k / 4) * size X
  progress : Finished m Y ∨ 31 * base up X Y ≤ change up X Y

theorem stage (hc : 1 ≤ C) (hk : 0 < k) (hs : Available a μ C k m) (up : Bool)
    (X : State) (hx : 0 < wt X) : ∃ Y : State, Stage a μ C k m up X Y := by
  obtain ⟨Y,h⟩ := run hc hk hs up X hx (repetitions C k)
  refine ⟨Y,h.weight,h.mono,h.cost,?_,?_⟩
  · exact h.count.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (one_stage hc hk m)) (size_nn X))
  rcases h.progress with hd | hp
  · exact Or.inl hd
  · right
    have hc' := zero_lt_one.trans_le hc
    have hb := mul_le_mul_of_nonneg_right (repetitions_lower C hk) (base_nn up X Y)
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hc')).mp
    linarith only [hb,hp]

lemma Stage.up (h : Stage a μ C k m true X Y) :
    Finished m Y ∨ 32 * X.V ≤ Y.V := by
  rcases h.progress with h | h
  · exact Or.inl h
  · right
    change 31 * X.V ≤ Y.V - X.V at h
    linarith only [h]

lemma Stage.down (h : Stage a μ C k m false X Y) :
    Finished m Y ∨ 32 * Y.V ≤ X.V := by
  rcases h.progress with h | h
  · exact Or.inl h
  · right
    change 31 * Y.V ≤ X.V - Y.V at h
    linarith only [h]

end WeightedHilbert.Rate.Schedule
