import WeightedHilbert.WarmupBridge

/-! Glue the steps and propagate the rational certificate to the whole profile. -/
noncomputable section
open MeasureTheory Set Real
namespace WeightedHilbert.Warmup

/-- The left endpoint of each step is supplied by the preceding step. -/
def strip : List Cell → ℝ → ℝ
  | [] => base
  | c::cs => join (edge c.r) (fun _ => rate c.g) (strip cs)

def profile (cs : List Cell) : ℝ → ℝ := join left base (strip cs)

def interiorA : ℕ → List Cell → ℝ
  | _, [] => 0
  | l, c::cs => log (1+c.g) * (1/edge l - 1/edge c.r) + interiorA c.r cs

def interiorJ : ℕ → List Cell → ℝ → ℝ
  | _, [], _ => 0
  | l, c::cs, y => rate c.g * step (edge l) (edge c.r) y + interiorJ c.r cs y

def majorant (cs : List Cell) (y : ℝ) : ℝ := 0.00125 + interiorJ start cs y

variable {l : ℕ} {cs : List Cell} {a b : Node} {x α β : ℝ}

lemma strip_bounds (h : cellsOK l cs = true) :
    Bounds (strip cs) (Ioi (edge l)) (interiorA l cs + ((3+2*log right)/right))
      (fun y => interiorJ l cs y + 5 * (1/right)) := by
  induction cs generalizing l with
  | nil =>
    have hl : l = stop := by simpa [cellsOK] using h
    simp only [strip, interiorA, interiorJ, zero_add, hl, edge_stop]
    exact far_tail right_ge
  | cons c cs ih =>
    obtain ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hl,hlr,hg,_⟩ := valid_data hc
    simp only [strip, interiorA, interiorJ, add_assoc]
    exact (single_step hl hlr hg).join (ih ht) hlr

lemma full_bounds (h : cellsOK start cs = true) :
    Bounds (profile cs) (Ioi 0) (0.001 + interiorA start cs) (majorant cs) := by
  have h' := strip_bounds h
  rw [edge_start] at h'
  have H := (near_tail left_pos left_le).join h' left_pos.le
  refine ⟨H.sub,H.pos,H.mass,H.int,H.A.trans ?_,fun y hy => (H.J y hy).trans ?_⟩
  · linarith only [tails_A]
  · unfold majorant
    linarith only [tails_J]

lemma interiorA_le (h : cellsOK l cs = true) :
    interiorA l cs ≤ scaled (aBound l cs) := by
  induction cs generalizing l with
  | nil => simp [interiorA, aBound, scaled]
  | cons c cs ih =>
    obtain ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp h
    rw [interiorA, aBound, scaled_add]
    exact add_le_add (aStep_bound hc) (ih ht)

lemma interiorJ_le (h : cellsOK l cs = true) (ha : 0 < a.d) :
    interiorJ l cs a.val ≤ scaled (jBound a l cs) := by
  induction cs generalizing l with
  | nil => simp [interiorJ, jBound, scaled]
  | cons c cs ih =>
    obtain ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp h
    rw [interiorJ, jBound, scaled_add]
    exact add_le_add (jStep_bound hc ha) (ih ht)

lemma interiorJ_chord (h : cellsOK l cs = true)
    (ha : 0 < a.d) (hb : 0 < b.d) (hs : spanOK a b l cs = true)
    (hx : x ∈ Icc a.val b.val)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hu : α+β = 1) (he : x = α*a.val+β*b.val) :
    interiorJ l cs x ≤ α * interiorJ l cs a.val + β * interiorJ l cs b.val := by
  induction cs generalizing l with
  | nil => simp [interiorJ]
  | cons c cs ih =>
    obtain ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hn,hs'⟩ := Bool.and_eq_true_iff.mp hs
    obtain ⟨hl,hlr,hg,_⟩ := valid_data hc
    have hw := step_chord hl hlr a.nonneg hx (noCut_imp ha hb hn) hα hβ hu he
    have hm := mul_le_mul_of_nonneg_left hw (rate_pos hg).le
    simp only [interiorJ]
    linarith only [hm, ih ht hs']

lemma majorant_chord (h : cellsOK start cs = true)
    (ha : 0 < a.d) (hb : 0 < b.d) (hs : spanOK a b start cs = true)
    (hx : x ∈ Icc a.val b.val)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hu : α+β = 1) (he : x = α*a.val+β*b.val) :
    majorant cs x ≤ α * majorant cs a.val + β * majorant cs b.val := by
  have hi := interiorJ_chord h ha hb hs hx hα hβ hu he
  unfold majorant
  linarith only [hi, hu]

lemma majorant_endpoint (h : cellsOK start cs = true)
    (ha : 0 < a.d) (hb : 0 < b.d) (h₀ : tangentOK cs a b = true) :
    (2+a.val+b.val)^2 * majorant cs a.val ≤ 4*5.707*(1+b.val) := by
  apply le_trans _ (tangent_bound ha hb h₀)
  exact mul_le_mul_of_nonneg_left (add_le_add_left (interiorJ_le h ha) _) (sq_nonneg _)

/-- The midpoint tangent is below 5.707/(1+x) by the square of
the displacement from the midpoint. -/
lemma tangent_to_goal {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x)
    (ht : (2+u+v)^2 * z ≤ 4*5.707*(1+u+v-x)) : (1+x)*z ≤ 5.707 := by
  have h := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1+x)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2+u+v)^2)
  linarith only [h, sq_nonneg (u+v-2*x)]

lemma piece_bound (h : cellsOK start cs = true) (ha : 0 < a.d)
    (hc : pieceOK cs a b = true) (hx : x ∈ Ioc a.val b.val) :
    (1+x) * majorant cs x ≤ 5.707 := by
  simp only [pieceOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hb,hs⟩,h₁⟩,h₂⟩ := hc
  have hab : 0 < b.val-a.val := sub_pos_of_lt (hx.1.trans_le hx.2)
  let u := (b.val-x)/(b.val-a.val)
  let v := (x-a.val)/(b.val-a.val)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.2) hab.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx.1.le) hab.le
  have ht : u+v = 1 := by unfold u v; field_simp; ring
  have he : x = u*a.val+v*b.val := by unfold u v; field_simp; ring
  have hj := majorant_chord h ha hb hs ⟨hx.1.le,hx.2⟩ hu hv ht he
  have h₃ := majorant_endpoint h ha hb h₁
  have h₄ := majorant_endpoint h hb ha h₂
  apply tangent_to_goal a.nonneg b.nonneg (a.nonneg.trans hx.1.le)
  apply le_trans (mul_le_mul_of_nonneg_left hj (sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left h₃ hu, mul_le_mul_of_nonneg_left h₄ hv, ht, he,
    congrArg (fun t => t * (a.val+b.val)) ht]

lemma grid_bound (h : cellsOK start cs = true) (ha : 0 < a.d)
    {bs : List Node} (hg : gridOK cs a bs = true) (hx : x ∈ Ioc a.val 1) :
    (1+x) * majorant cs x ≤ 5.707 := by
  induction bs generalizing a with
  | nil =>
    have hn : a.d ≤ a.n := by simpa [gridOK] using hg
    have ha' : 1 ≤ a.val := by
      unfold Node.val
      rw [le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast hn
    exact False.elim (hx.1.not_ge (hx.2.trans ha'))
  | cons b bs ih =>
    obtain ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp hg
    rcases le_or_gt x b.val with he | he
    · exact piece_bound h ha hc ⟨hx.1,he⟩
    · have hb : 0 < b.d := by
        simp only [pieceOK, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.1.1.1
      exact ih hb ht ⟨he,hx.2⟩

end WeightedHilbert.Warmup
