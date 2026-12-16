import WeightedHilbert.ProfileMean

/-!
# Giving a gap the mass of the whole block

A bound for the oscillation of the ratios lets us estimate the full
mass in terms of the mass at any chosen site and the errors on the
block. Thus the cost of a distorted gap is detected even if the two
coefficients on that gap both vanish.
-/
noncomputable section
open Finset
namespace WeightedHilbert.Profile.Block
open Strings Gap

variable {n : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {a : ℝ} (R : Block b)

def weights (u : Fin n → ℂ) (I : Fin R.len) := sizeOf b u (R.site I)

def distortion (x : Fin n → ℝ) (I : Fin R.len) :=
  if h : I.val+1 < R.len then
    let J : Fin R.len := ⟨I.val+1,h⟩
    1 - min (b (R.site I)) (b (R.site J)) / (x (R.site J)-x (R.site I))
  else 0

/-- The cost of one site. The last site has no gap charge. -/
def contribution (x : Fin n → ℝ) (u : Fin n → ℂ) (a : ℝ) (I : Fin R.len) :=
  deviation (R.weights u) (R.model a) I + R.distortion x I * ∑ k, R.weights u k

lemma distortion_bounds (hx : StrictMono x) (hb : Admissible x b) (I : Fin R.len) :
    0 ≤ R.distortion x I ∧ R.distortion x I ≤ 1 ∧
      R.distortion x I ≤ 16*right x b (R.site I) := by
  by_cases h : I.val+1 < R.len
  · let J : Fin R.len := ⟨I.val+1,h⟩
    have hi : I.val+1 = J.val := rfl
    have he := R.step hi
    have hj : R.site I < R.site J := by omega
    have hg := sub_pos.mpr (hx hj)
    have hv := (min_le_max : min (b (R.site I)) (b (R.site J)) ≤ max (b (R.site I)) (b (R.site J))).trans
      (Compression.max_le_gap hx hb hj)
    have h₁ := (div_le_one hg).mpr hv
    have h₂ := div_nonneg (le_min (hb.pos (R.site I)).le (hb.pos (R.site J)).le) hg.le
    have hs := R.similar hi
    unfold Similar at hs
    rw [distortion,dif_pos h,right_eq he,loss,if_pos hs]
    dsimp only
    change 0 ≤ 1 - min (b (R.site I)) (b (R.site J)) / (x (R.site J)-x (R.site I)) ∧ _
    refine ⟨sub_nonneg.mpr h₁,sub_le_self _ h₂,?_⟩
    dsimp [J] at h₁ h₂ ⊢
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 16),le_min_iff]
    constructor <;> linarith
  · rw [distortion,dif_neg h]
    exact ⟨le_rfl,zero_le_one,mul_nonneg (by norm_num) (right_range hx hb _).1⟩

lemma contribution_nonneg (hx : StrictMono x) (hb : Admissible x b) (u : Fin n → ℂ)
    (a : ℝ) (I : Fin R.len) :
    0 ≤ R.contribution x u a I :=
  add_nonneg (sq_nonneg _) (mul_nonneg (R.distortion_bounds hx hb I).1
    (sum_nonneg fun _ _ => size_nonneg hb.pos u _))

variable (p : Plan x b u a)

def budget := ∑ I, charge p (R.site I)

lemma to_mean (ha : TestPoint a) (hx : StrictMono x) (hb : Admissible x b) (I : Fin R.len) :
    (ratio (R.weights u) (R.model a) I - rms (R.weights u) (R.model a))^2 ≤ 84*R.budget p := by
  refine to_rms (fun i => size_nonneg hb.pos u _) (R.model_range ha) ?_ I
  have hn : R.len ≤ 43 := by have := R.active; omega
  exact oscillation hn (fun i => charge_nonneg p hx hb (R.site i))
    (fun _ _ h => R.neighbors p ha hx hb h)

lemma single (ha : TestPoint a) (hx : StrictMono x) (hb : Admissible x b) (I : Fin R.len) :
    R.contribution x u a I ≤ 55000 * R.budget p := by
  have hn : R.len ≤ 43 := by have := R.active; omega
  have hm := R.model_range ha
  have hw : ∀ i, 0 ≤ R.weights u i := fun i => size_nonneg hb.pos u (R.site i)
  have he := R.to_mean p ha hx hb I
  have ha₁ := weight_bound hw hm hn I he
  have hc : 0 ≤ R.budget p := sum_nonneg fun _ _ => charge_nonneg p hx hb _
  have h₁ := mul_le_mul (hm I).2.le he (sq_nonneg _) (by norm_num)
  obtain ⟨h₂,h₃,h₄⟩ := R.distortion_bounds hx hb I
  have h₅ : right x b (R.site I) * R.weights u I ≤ R.budget p :=
    (gap_le p hx hb (R.site I)).trans
      (single_le_sum (f := fun i => charge p (R.site i))
        (fun _ _ => charge_nonneg p hx hb _) (mem_univ I))
  rw [contribution,deviation_eq hw hm]
  linarith only [h₁,h₅,hc,mul_le_mul_of_nonneg_left ha₁ h₂,
    mul_le_mul_of_nonneg_right h₃ hc,mul_le_mul_of_nonneg_right h₄ (hw I)]

theorem combined (ha : TestPoint a) (hx : StrictMono x) (hb : Admissible x b) :
    (∑ I, R.contribution x u a I) ≤ 2500000*R.budget p := by
  have hs := sum_le_sum (s := univ) fun I _ => R.single p ha hx hb I
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc] at hs
  refine hs.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => charge_nonneg p hx hb _))
  have hn : R.len ≤ 43 := by have := R.active; omega
  linarith only [show (R.len:ℝ) ≤ 43 by exact_mod_cast hn]

end WeightedHilbert.Profile.Block
