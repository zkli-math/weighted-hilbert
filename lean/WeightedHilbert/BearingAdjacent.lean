import WeightedHilbert.BearingBudget
/-!
# From the two comparisons to phases at neighboring sites

Weights enter once through the error in replacing a logarithm, and once
through the uncovered portion of the line.
-/
noncomputable section
open MeasureTheory ComplexConjugate Finset
open scoped Classical
namespace WeightedHilbert.Bearing
open Profile

variable {n : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {s : Finset (Block b)}
    {a μ C : ℝ} {B : Block b}

def measured (x : Fin n → ℝ) (u : Fin n → ℂ) (p q : Fin n) :=
  angle (x p) (x q) (logPart x u 0 p) (logPart x u 0 q)

def proposed (x : Fin n → ℝ) (s : Finset (Block b)) (a : ℝ)
    (B : Block b) (i j : Fin B.len) := angle (x (B.site i)) (x (B.site j))
    (bill x s B a i) (bill x s B a j)

lemma read_pair (law : ArgumentLaw) (hc : Crossing a μ) (hx : StrictMono x)
    (hb : ∀ i, 0 < b i) (hs : Selected x b u s) (hmax : IsPhaseMax x 0 u)
    (hB : B ∈ s) (i j : Fin B.len) (hi : i.val+1 = j.val) :
    ‖unit (u (B.site i)) * conj (unit (u (B.site j))) -
        modelUnit a i * conj (modelUnit a j)‖ =
    ‖circle (measured x u (B.site i) (B.site j)) - circle (adjusted a i j)‖ := by
  have he := B.step hi
  have hl : x (B.site i) < x (B.site j) := hx (by omega)
  have hu : circle (measured x u (B.site i) (B.site j)) =
      Complex.I * unit (u (B.site i)) * conj (unit (u (B.site j))) :=
    (law hx.injective le_rfl hmax hl (hs.nonzero hb hB i) (hs.nonzero hb hB j)).2
  rw [hu,adjusted_identity law hc B.active i j hi,mul_assoc,mul_assoc Complex.I (modelUnit a i),
    ← mul_sub,norm_mul,Complex.norm_I,one_mul]

theorem bill_error (law : ArgumentLaw) (hx : StrictMono x) (hb : ∀ i, 0 < b i)
    (hs : Selected x b u s) (hmax : IsPhaseMax x 0 u) (hl : Layout x b s)
    (hB : B ∈ s) (i j : Fin B.len) (hi : i.val+1 = j.val)
    (h₁ : Paid (x (B.site i)) (bill x s B a i)) (h₂ : Paid (x (B.site j)) (bill x s B a j))
    (hp : Integrable (weighted (x (B.site i)) (x (B.site j))
               (bill x s B a i) (bill x s B a j))) :
    weightB u B * ‖circle (measured x u (B.site i) (B.site j)) -
                     circle (proposed x s a B i j)‖^2 ≤
      64000 * (loss x u s a B i + loss x u s a B j) := by
  have he := B.step hi
  have hj : x (B.site i) < x (B.site j) := hx (by omega)
  have hw := (hs.positive B hB).le
  have hh := (law hx.injective le_rfl hmax hj (hs.nonzero hb hB i) (hs.nonzero hb hB j)).1
  have hlen : x (B.site j)-x (B.site i) ≤ 2*radius B := (hl.regular B hB).step i j hi
  have hbound (r : Fin B.len) :
      weightB u B*(x (B.site j)-x (B.site i)) ≤ 2000*mass u (B.site r) := by
    have hdist : x (B.site j)-x (B.site i) ≤ 2*b (B.site r) :=
      hlen.trans (mul_le_mul_of_nonneg_left (hl.range B hB r).1 (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left hdist hw,hs.lower_mass hb hB r]
  exact angle_loss hw fun t ht ht' =>
    weight_angle hj ht ht' hw (mass_nonneg u _) (mass_nonneg u _) (hbound i) (hbound j)
      (siteLaw x hx.injective u 0 le_rfl hmax _ (hs.nonzero hb hB i)).1
      (siteLaw x hx.injective u 0 le_rfl hmax _ (hs.nonzero hb hB j)).1 h₁ h₂ hh hp

def factor (C : ℝ) := 256004 + 2000*C

def bound (x : Fin n → ℝ) (u : Fin n → ℂ) (s : Finset (Block b))
    (a μ C : ℝ) (B : Block b) :=
  factor C * (chargeB x s B + reserve x u s a μ C B / weightB u B)

lemma squared_chord {W C R E G t y z : ℝ} (hw : 0 < W) (hc : 1 ≤ C)
    (hr : 0 ≤ R) (he : 0 ≤ E) (hg : W*G ≤ 1000 * E)
    (h : R+G ≤ 1 → W * ‖circle t-circle y‖^2 ≤ 128000*E ∧
      (y-z)^2 ≤ C*(R+G)) :
    ‖circle t-circle z‖^2 ≤ factor C * (R + E/W) := by
  have hh := le_div_iff₀ hw |>.mpr (show G*W ≤ 1000 * E by rwa [mul_comm G])
  have hp : 0 ≤ E/W := div_nonneg he hw.le
  rw [mul_div_assoc] at hh
  have hc' : 0 ≤ C := by linarith
  have hg' := mul_le_mul_of_nonneg_left hh hc'
  by_cases h₀ : R+G ≤ 1
  · obtain ⟨h₁,h₂⟩ := h h₀
    have h₃ : ‖circle t-circle y‖^2 ≤ 128000 * (E/W) := by
      rw [← mul_div_assoc,le_div_iff₀ hw,mul_comm]
      exact h₁
    have h₄ := pow_le_pow_left₀ (norm_nonneg _) (circle_chord y z) 2
    rw [sq_abs] at h₄
    have ht := norm_sub_le (circle t - circle y) (circle z - circle y)
    rw [sub_sub_sub_cancel_right,norm_sub_rev (circle z)] at ht
    have ht' := pow_le_pow_left₀ (norm_nonneg _) ht 2
    unfold factor
    linarith only [ht',h₃,h₄,h₂,hg',mul_nonneg hc' hr,hp,hr,
      sq_nonneg (‖circle t-circle y‖-‖circle y-circle z‖)]
  · have ht := pow_le_pow_left₀ (norm_nonneg _) (circle_crude t z) 2
    unfold factor
    linarith only [ht,h₀,hh,hp,hr,mul_nonneg hc' hr,mul_nonneg hc' hp]

theorem block_estimate (law : ArgumentLaw) (hc : Crossing a μ)
    (hx : StrictMono x) (hb : ∀ i, 0 < b i) (hs : Selected x b u s)
    (hmax : IsPhaseMax x 0 u) (hl : Layout x b s) (hB : B ∈ s)
    (hC : 1 ≤ C) (hr : 0 ≤ chargeB x s B) {g : Fin B.len → ℝ}
    (hp : ∀ i, 0 ≤ g i ∧ Paid (x (B.site i)) (bill x s B a i) ∧
      b (B.site i) * price (x (B.site i)) (bill x s B a i) + g i ≤
       2*Real.pi*μ + C*chargeB x s B)
    (hq : chargeB x s B + (∑ r, g r) ≤ 1 → ∀ i j : Fin B.len, i.val+1 = j.val →
      Integrable (weighted (x (B.site i)) (x (B.site j)) (bill x s B a i) (bill x s B a j)) ∧
      (proposed x s a B i j - adjusted a i j)^2 ≤ C * (chargeB x s B + ∑ r, g r)) :
    0 ≤ bound x u s a μ C B ∧ Adjacent a u B (bound x u s a μ C B) := by
  have hw := hs.positive B hB
  have hc₀ := show 0 < C by linarith only [hC]
  have ha (i : Fin B.len) :=
    allowance_lower hx hb hs hmax hB i (hp i).1 (hp i).2.1 (hp i).2.2
  have hg (i) : 0 ≤ weightB u B*g i/1000 :=
    div_nonneg (mul_nonneg hw.le (hp i).1) (by norm_num)
  have he (i) : loss x u s a B i ≤ allowance x u s a μ C B i :=
    (le_add_of_nonneg_right (hg i)).trans (ha i)
  have ht (i) (_ : i ∈ univ) : 0 ≤ allowance x u s a μ C B i :=
    (loss_nn x u s a B i).trans (he i)
  have hv : 0 ≤ reserve x u s a μ C B := sum_nonneg ht
  have hf (i) : loss x u s a B i ≤ reserve x u s a μ C B :=
    (he i).trans (single_le_sum ht (mem_univ i))
  have hsum : weightB u B * (∑ i, g i) ≤ 1000 * reserve x u s a μ C B := by
    have h := sum_le_sum (s := univ) fun i _ =>
      (le_add_of_nonneg_left (loss_nn x u s a B i)).trans (ha i)
    rw [← sum_div,← mul_sum] at h
    unfold reserve
    linarith only [h]
  refine ⟨by unfold bound factor; positivity, ?_⟩
  intro i j hi
  rw [read_pair law hc hx hb hs hmax hB i j hi]
  apply squared_chord (y := proposed x s a B i j) hw hC hr hv hsum
  intro h
  obtain ⟨hpq,hq'⟩ := hq h i j hi
  have ha' := bill_error law hx hb hs hmax hl hB i j hi (hp i).2.1 (hp j).2.1 hpq
  exact ⟨by linarith only [ha',hf i,hf j],hq'⟩

end WeightedHilbert.Bearing
