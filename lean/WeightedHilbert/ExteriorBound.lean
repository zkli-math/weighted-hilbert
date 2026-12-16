import WeightedHilbert.ExteriorSound

/-!
# The fourth order saving

The rational bound at the midpoint and the integral remainder are
put in the same units here. The parameter a is any certified test point.
-/
noncomputable section
open Set ComplexConjugate
namespace WeightedHilbert.Exterior
open Regular

variable {n : ℕ} {v : Fin n → ℂ} {a t x y : ℝ}

lemma reflect (hn : 33 ≤ n) (hn' : n ≤ 55) (ha : TestPoint a)
    (hv : Q n a (regularLevel n a) v = 1) (i : Fin n) : v i.rev = conj (v i) := by
  have he : (fun j => conj (v j.rev)) = v := by
    apply Q_injective hn hn' ha
    funext j
    rw [Q_reflect,hv,Pi.one_apply,Pi.one_apply,map_one]
  simpa using (congrFun he i.rev).symm

lemma coef_nonneg (hn : 33 ≤ n) (hn' : n ≤ 55) (ha : TestPoint a)
    (hv : Q n a (regularLevel n a) v = 1) :
    0 ≤ a*((n:ℝ)+1)*center n ^ 2 - 500 - 1/108*M v^2 := by
  have hlo : (33:ℝ) ≤ n := by exact_mod_cast hn
  have hhi : (n:ℝ) ≤ 55 := by exact_mod_cast hn'
  have hm : M v ≤ 385 := by
    have hh : M v ≤ ∑ _ : Fin n, (7:ℝ) := Finset.sum_le_sum fun i _ =>
      (Approx.range hn hn' i (Q_masses hn hn' ha hv i)).2.le
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using hh.trans (by simp; linarith)
  have hm' : 0 ≤ M v := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hc : 17 ≤ center n := by unfold center; linarith
  have ht : 241/250*34 * (17:ℝ)^2 ≤ a*((n:ℝ)+1)*center n ^ 2 :=
    mul_le_mul (mul_le_mul (parameter_lower ha) (by linarith) (by norm_num) ha.pos.le)
      (pow_le_pow_left₀ (by norm_num) hc 2) (by norm_num) (by have := ha.pos; positivity)
  linarith only [ht, pow_le_pow_left₀ hm' hm 2]

def parameter (n : ℕ) (y : ℝ) := 1 / (center n - (1-1/y))

lemma regime (hn : 33 ≤ n) (hn' : n ≤ 55) (hy : y ∈ Ioc (0:ℝ) (1/200)) :
    Seen n (1-1/y) (parameter n y) ∧ parameter n y ≤ 1/216 ∧
      y ≤ 227/200*parameter n y := by
  have hlo : (33:ℝ) ≤ n := by exact_mod_cast hn
  have hhi : (n:ℝ) ≤ 55 := by exact_mod_cast hn'
  have hc : 17 ≤ center n := by unfold center; linarith
  have hc' : center n ≤ 28 := by unfold center; linarith
  have hi : 200 ≤ 1/y := (le_div_iff₀ hy.1).mpr (by linarith [hy.2])
  have hd : 216 ≤ center n - (1-1/y) := by linarith
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ)<216) hd
  unfold parameter
  refine ⟨⟨fun j => ?_, one_div_pos.mpr hp, by simp⟩,
    one_div_le_one_div_of_le (by norm_num) hd, ?_⟩
  · unfold grid
    linarith [Nat.cast_nonneg (α := ℝ) j.val]
  · rw [← mul_div_assoc, mul_one, le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_right hc' hy.1.le, hy.2, mul_one_div_cancel hy.1.ne']

lemma fifth (ht : 0 < t) (ht' : t ≤ 1/216) (hy : 0 < y) (hy' : y ≤ 227/200*t) :
    y^5 ≤ 1/108*t^4 := by
  calc
    _ ≤ (227/200*t)^5 := pow_le_pow_left₀ hy.le hy' 5
    _ = (227/200)^5*t*t^4 := by ring
    _ ≤ 1/108*t^4 := mul_le_mul_of_nonneg_right
      (by linarith only [ht,ht']) (by positivity)

lemma interval_bound (h : Seen n x t) (hx : x < 0) :
    t^2 + center n^2*t^4 ≤ 1/((-x)*((n:ℝ)+1-x)) := by
  have hp := h.positive
  have hd : t^2 * ((-x)*((n:ℝ)+1-x)) = 1-center n^2*t^2 := by
    have e := (eq_div_iff hp.ne').mp h.change
    have hl : (n:ℝ)+1 = 2*center n := by unfold center; ring
    rw [hl]
    linear_combination ((center n-x)*t + 1) * e
  have hpos : 0 < (-x)*((n:ℝ)+1-x) := mul_pos (by linarith)
    (sub_pos.mpr (lt_trans hx (by positivity)))
  apply (le_div_iff₀ hpos).mpr
  calc
    _ = (1+center n^2*t^2) * (t^2 * ((-x)*((n:ℝ)+1-x))) := by ring
    _ ≤ 1 := by rw [hd]; nlinarith [sq_nonneg (center n^2*t^2)]

/-- The fourth power saving in the units of the passing price. -/
theorem fourth (hn : 33 ≤ n) (hn' : n ≤ 55) (ha : TestPoint a)
    (hv : Q n a (regularLevel n a) v = 1)
    (i : Fin n) (hi : i.val = 0) (hy : y ∈ Ioc (0:ℝ) (1/200)) :
    let D := 2*Real.pi*a
    let t := parameter n y
    let x := 1-1/y
    (y * Stopping.B (ray (mass v) D i) (ray (mass v) D i.rev) y 1 -
      D/((n:ℝ)+1-x)) / (2*Real.pi) ≤ a*((n:ℝ)+1) / ((-x)*((n:ℝ)+1-x)) - 500*t^4 := by
  obtain ⟨ht,ht',hy'⟩ := regime hn hn' hy
  have hmax := phase_max_of_solution (Q_bound hn hn' ha) (Q_cauchy hv)
  have hE := Q_budget (regular_model hn hn' ha) ha.pos hv
  have hc := checked hn hn' ha hv (s := parameter n y ^ 2)
    ⟨sq_nonneg _, (pow_le_pow_left₀ ht.positive.le ht' 2).trans_eq (by norm_num)⟩
  have hs := speed_le ht hmax (reflect hn hn' ha hv) hE ha.pos hc (coef_nonneg hn hn' ha hv)
  have hp := (compare_price hmax (Q_masses_pos hn hn' ha hv) (Q_symmetry hn hn' ha hv)
    (2*Real.pi*a) i hi hy.1).2
  have hx : 1-1/y < 0 := by
    have hh : 200 ≤ 1/y := (le_div_iff₀ hy.1).mpr (by linarith [hy.2])
    linarith
  have hl := mul_le_mul_of_nonneg_left (interval_bound ht hx)
    (show 0 ≤ a*((n:ℝ)+1) by have := ha.pos; positivity)
  have hm := mul_le_mul_of_nonneg_left (fifth ht.positive ht' hy.1 hy') (sq_nonneg (M v))
  change _ - _ ≤ M v^2 * y^5 at hp
  dsimp only
  simp only [mul_one_div] at hl
  linarith only [hp, hs, hl, hm]

lemma reserve_cancel (n : ℕ) (a : ℝ) (hy : y ∈ Ioc (0:ℝ) (1/200)) :
    let x := 1-1/y
    (2*Real.pi*a)/((n:ℝ)+1-x) + (2*Real.pi)*(a*((n:ℝ)+1) / ((-x)*((n:ℝ)+1-x))) =
      y*(2*Real.pi*a)/(1-y) := by
  let x := 1-1/y
  have hp := hy.1
  have hx : x < 0 := by
    have hh : 200 ≤ 1/y := (le_div_iff₀ hy.1).mpr (by linarith [hy.2])
    dsimp [x]
    linarith
  have ht : 0 < (n:ℝ)+1-x := sub_pos.mpr (lt_trans hx (by positivity))
  have he : -x = (1-y)/y := by dsimp [x]; field_simp; ring
  have hn : 0 < 1-y := by linarith [hy.2]
  have hx' : 0 < -x := by linarith
  change (2*Real.pi*a)/((n:ℝ)+1-x) + (2*Real.pi)*(a*((n:ℝ)+1) / ((-x)*((n:ℝ)+1-x))) = _
  calc
    _ = 2*Real.pi*a/(-x) := by field_simp [hx.ne]; ring
    _ = _ := by rw [he]; field_simp

theorem saving (hn : 33 ≤ n) (hn' : n ≤ 55) (ha : TestPoint a)
    (hv : Q n a (regularLevel n a) v = 1) (i : Fin n) (hi : i.val = 0)
    (hy : y ∈ Ioc (0:ℝ) (1/200)) :
    Stopping.B (ray (mass v) (2*Real.pi*a) i) (ray (mass v) (2*Real.pi*a) i.rev) y 1 +
      1000*Real.pi*(parameter n y)^4/y ≤ (2*Real.pi*a)/(1-y) := by
  have h := (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mp (fourth hn hn' ha hv i hi hy)
  have hk := reserve_cancel n a hy
  apply le_of_mul_le_mul_left _ hy.1
  rw [mul_add, mul_div_cancel₀ _ hy.1.ne', ← mul_div_assoc]
  dsimp only at hk
  linarith only [h,hk]

theorem entry (hn : 33 ≤ n) (hn' : n ≤ 55) (ha : TestPoint a)
    (hv : Q n a (regularLevel n a) v = 1) (i : Fin n) (hi : i.val = 0)
    (hy : y ∈ Ioc (0:ℝ) (1/200)) {δ : ℝ} (hδ : δ ≤ 1) :
    (1-y) * (Stopping.B (ray (mass v) (2*Real.pi*a) i)
      (ray (mass v) (2*Real.pi*a) i.rev) y 1 + δ*y^3) ≤ 2*Real.pi*a := by
  have he := saving hn hn' ha hv i hi hy
  have ht := (regime hn hn' hy).2.2
  have hz : 0 < 1-y := by linarith [hy.2]
  have hw : δ*y^3 ≤ 1000*Real.pi*(parameter n y)^4/y := by
    apply (le_div_iff₀ hy.1).mpr
    have hp := hy.1
    calc
      _ = δ*y^4 := by ring
      _ ≤ (227/200*parameter n y)^4 :=
        (mul_le_of_le_one_left (by positivity) hδ).trans (pow_le_pow_left₀ hp.le ht 4)
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (by positivity)
  rw [mul_comm, ← le_div_iff₀ hz]
  exact (add_le_add_left hw _).trans he

end WeightedHilbert.Exterior

