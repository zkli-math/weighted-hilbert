import WeightedHilbert.WarmupChecks
import WeightedHilbert.WarmupConvex
import WeightedHilbert.WarmupTails

/-! Translate each arithmetic check to the corresponding real inequality. -/
noncomputable section
open MeasureTheory Set Real
namespace WeightedHilbert.Warmup

def edge (l : ℕ) : ℝ := l / (V : ℝ)
def Node.val (y : Node) : ℝ := y.n / (y.d : ℝ)
def Cell.g (c : Cell) : ℝ := c.n / (c.d : ℝ)

lemma V_pos : 0 < V := by decide

lemma edge_pos {l : ℕ} (hl : 0 < l) : 0 < edge l := by
  have hv := V_pos
  unfold edge
  positivity

lemma edge_mono {l r : ℕ} (hlr : l ≤ r) : edge l ≤ edge r :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr hlr) (by positivity)

lemma Node.nonneg (y : Node) : 0 ≤ y.val := by unfold val; positivity

lemma edge_start : edge start = left := by norm_num [start, edge, V, left]
lemma edge_stop : edge stop = right := by norm_num [stop, edge, V, right]

variable {l r : ℕ} {c : Cell} {a b y : Node}

lemma valid_iff : valid l c = true ↔
    0 < l ∧ l < c.r ∧ 0 < c.n ∧ 0 < c.d ∧
    logOK c.n c.d c.f = true ∧ logOK c.d c.n c.k = true := by
  simp [valid, and_assoc]

lemma valid_data (h : valid l c = true) :
    0 < edge l ∧ edge l ≤ edge c.r ∧ 0 < c.g ∧
    log (1+c.g) ≤ scaled c.f ∧ rate c.g ≤ scaled c.k := by
  obtain ⟨hl,hlr,hn,hd,hf,hk⟩ := valid_iff.mp h
  refine ⟨edge_pos hl, edge_mono hlr.le, by unfold Cell.g; positivity,
    logOK_bound hd hf, ?_⟩
  rw [rate, Cell.g, one_div, inv_div]
  exact logOK_bound hn hk

lemma aStep_bound (h : valid l c = true) :
    log (1+c.g) * (1/edge l - 1/edge c.r) ≤
      scaled (roundUp c.f (V*(c.r-l)) (l*c.r)) := by
  obtain ⟨hl,hlr,_,hf,_⟩ := valid_data h
  obtain ⟨hl',hlr',_⟩ := valid_iff.mp h
  have hr' := hl'.trans hlr'
  have hv := V_pos
  apply le_trans (mul_le_mul_of_nonneg_right hf
    (sub_nonneg.mpr (one_div_le_one_div_of_le hl hlr)))
  have he : 1/edge l - 1/edge c.r = (↑(V*(c.r-l) : ℕ) : ℝ) / (↑(l*c.r : ℕ) : ℝ) := by
    unfold edge
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hlr'.le]
    field_simp
  rw [he]
  exact roundUp_bound _ _ (by positivity)

lemma cut_iff (hy : 0 < y.d) :
    2*y.val*edge r ≤ 1 ↔ 2*y.n*r ≤ y.d*V := by
  have hv := V_pos
  unfold Node.val edge
  field_simp
  norm_cast

lemma cut_iff' (hy : 0 < y.d) :
    1 ≤ 2*y.val*edge r ↔ y.d*V ≤ 2*y.n*r := by
  have hv := V_pos
  unfold Node.val edge
  field_simp
  norm_cast

lemma noCut_imp (ha : 0 < a.d) (hb : 0 < b.d) (h : noCut a b l r = true) :
    NoCrossing (edge l) (edge r) a.val b.val := by
  rw [NoCrossing, cut_iff hb, cut_iff' ha, cut_iff hb, cut_iff' ha]
  simpa [noCut, or_assoc] using h

lemma kernPlus_bound (hlr : l ≤ r) (hy : 0 < y.d) (k : ℕ) :
    scaled k * whole (edge l) (edge r) y.val ≤ scaled (kernPlus l r k y) := by
  have hv := V_pos
  apply le_trans _ (roundUp_bound _ _
    (by positivity : 0 < (y.d*V+y.n*l)*(y.d*V+y.n*r)))
  exact le_of_eq (congrArg (scaled k * ·) (by
    unfold whole edge Node.val
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hlr]
    push_cast
    field_simp))

lemma sub_pos (hy : 0 < y.d) (h : 2*y.n*l ≤ y.d*V) : y.n*l < y.d*V := by
  have hp := Nat.mul_pos hy V_pos
  rw [mul_assoc] at h
  omega

lemma kernMinus_bound (hlr : l ≤ r) (hy : 0 < y.d) (k : ℕ) :
    scaled k * backwardStep (edge l) (edge r) y.val ≤ scaled (kernMinus l r k y) := by
  have hv := V_pos
  unfold backwardStep kernMinus
  simp only [cut_iff hy]
  split_ifs with hr hl
  · have hl := (Nat.mul_le_mul_left (2*y.n) hlr).trans hr
    have hl' := sub_pos hy hl
    have hr' := sub_pos hy hr
    have h₁ : 0 < (y.d:ℝ)*V - y.n*l := sub_pos_of_lt (by exact_mod_cast hl')
    have h₂ : 0 < (y.d:ℝ)*V - y.n*r := sub_pos_of_lt (by exact_mod_cast hr')
    apply le_trans _ (roundUp_bound _ _
      (Nat.mul_pos (Nat.sub_pos_of_lt hl') (Nat.sub_pos_of_lt hr')))
    apply le_of_eq
    congr 1
    unfold whole edge Node.val
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hlr, Nat.cast_mul,
      Nat.cast_sub hl'.le, Nat.cast_sub hr'.le]
    push_cast
    have h₃ : 0 < 1 + -((y.n:ℝ)/y.d) * ((l:ℝ)/V) := by
      field_simp
      linarith
    have h₄ : 0 < 1 + -((y.n:ℝ)/y.d) * ((r:ℝ)/V) := by
      field_simp
      linarith
    field_simp
    ring
  · have hl' := sub_pos hy hl
    have hn : 0 < y.n := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn] at hr
      simp at hr
    apply le_trans _ (roundUp_bound _ _ (Nat.mul_pos hn (Nat.sub_pos_of_lt hl')))
    apply le_of_eq
    congr 1
    unfold partialStep edge Node.val
    rw [Nat.cast_mul, Nat.cast_sub hl, Nat.cast_mul y.n, Nat.cast_sub hl'.le]
    push_cast
    have h₁ : 0 < (y.d:ℝ)*V - y.n*l := sub_pos_of_lt (by exact_mod_cast hl')
    have h₂ : 0 < 1 - (y.n:ℝ)/y.d * ((l:ℝ)/V) := by
      field_simp
      linarith
    field_simp
    ring
  · simp [scaled]

lemma step_nonneg' {u v x : ℝ} (hu : 0 < u) (huv : u ≤ v) (hx : 0 ≤ x) :
    0 ≤ step u v x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    simp [step, backwardStep, whole]
    linarith
  · exact step_nonneg hu huv h

lemma jStep_bound (h : valid l c = true) (hy : 0 < y.d) :
    rate c.g * step (edge l) (edge c.r) y.val ≤
      scaled (kernPlus l c.r c.k y + kernMinus l c.r c.k y) := by
  obtain ⟨hl,hlr,_,_,hk⟩ := valid_data h
  have h' := (valid_iff.mp h).2.1.le
  apply le_trans (mul_le_mul_of_nonneg_right hk (step_nonneg' hl hlr y.nonneg))
  rw [step, mul_add, scaled_add]
  exact add_le_add (kernPlus_bound h' hy _) (kernMinus_bound h' hy _)

lemma tangent_bound {cs : List Cell} (ha : 0 < a.d) (hb : 0 < b.d)
    (h : tangentOK cs a b = true) :
    (2+a.val+b.val)^2 * (0.00125 + scaled (jBound a start cs)) ≤
      4*5.707*(1+b.val) := by
  unfold tangentOK at h
  have hc : (2*(a.d:ℝ)*b.d + a.n*b.d + b.n*a.d)^2 *
      (1250000000 + (jBound a start cs:ℝ)) ≤
      (4*5707000000000)*(b.d+(b.n:ℝ))*b.d*(a.d:ℝ)^2 := by
    exact_mod_cast (of_decide_eq_true h)
  unfold Node.val scaled D
  push_cast
  field_simp
  linarith only [hc]

end WeightedHilbert.Warmup
