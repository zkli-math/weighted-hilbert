import WeightedHilbert.TabPointProfiles
import WeightedHilbert.TabLift

/-!
# From the five polynomial modes to the scalar ray tests

At an entrance with an odd receiving label the opposite exponent is
independent of the ratio. For label one, the constant end profile
and a single stronger affine comparison cover the whole interval.
-/
noncomputable section
open Set
namespace WeightedHilbert.Tab
open Strings Stopping

variable {P : ℝ → ℝ} {U : ℝ → ℝ → ℝ} {d : ℝ} {l h : ℚ} {X : List ℚ} {V : List ℤ}

theorem FrontPoints.front (hf : FrontPoints P U h) : Front P U h :=
  ⟨hf.low,hf.high⟩

theorem EnterPoints.front (hf : EnterPoints (line X V) U h)
    (hp : lineCheck X V = true) (hh : 0 < (h:ℝ)) :
    Front (line X V) U h := by
  refine ⟨fun y hy _ => hf y ⟨hy.1,hy.2.le⟩,?_⟩
  intro y hy hhigh
  have hgt := (div_lt_iff₀ (by positivity : 0 < 1+(h:ℝ))).mp hhigh
  have hden : 0 < 1-(1-(h:ℝ))*y := by nlinarith only [hgt,hy.2]
  have half : 1/2 ≤ w h y := by
    rw [w,le_div_iff₀ hden]
    linarith only [hgt]
  have he := line_flat hp half
  have hb : U y y ≤ line X V (w h y)/(1-(1-(h:ℝ))*y) := hf y ⟨hy.1,hy.2.le⟩
  rw [he] at hb
  apply (mul_le_mul_of_nonneg_left hb (by linarith only [hy.2] : 0 ≤ 2*(1-y))).trans
  rw [← mul_div_assoc,div_le_iff₀ hden,mul_comm (line X V (1/2))]
  exact mul_le_mul_of_nonneg_right (by linarith only [hgt])
    ((profile_of_lineCheck hp).pos _ (by norm_num)).le

theorem BackPoints.back {mix : Bool} (hf : BackPoints X P U d l h mix)
    (hflat : mix = false → ∀ y z, U y z = U y y) :
    Back (knots X) P U d l h := by
  have eq (y z : ℝ) : U y z = U y (if mix then z else y) := by
    cases mix with
    | true => rfl
    | false => exact hflat rfl y z
  refine ⟨?_,?_,?_⟩
  · intro y _ hy₁ hy₂
    rw [eq]
    simpa only [Point,mul_zero,add_zero] using hf.first y ⟨hy₁,hy₂⟩
  · intro g hg y hy
    rw [eq]
    rcases hg with rfl|rfl
    · exact hf.edge l (Or.inl rfl) y hy
    · exact hf.edge h (Or.inr rfl) y hy
  · rintro x ⟨z,hz,rfl⟩ _ y _ hy₁ hy₂
    rw [eq]
    exact hf.knot z hz y ⟨hy₁,hy₂⟩

theorem FlatPoints.back {E : Ends} {Y : Set ℝ} (hf : FlatPoints U)
    (he : EndValid E Y) (hflat : ∀ y z, U y z = U y y) :
    Back Y (E.Z 0) U (E.M 0) 0 σ := by
  have hu (y z : ℝ) (hy : 0 < y) (hy' : y ≤ σ) : U y z ≤ D₀ := by
    have hi : U y y ≤ D₀ + y*(-100/10^13) := hf y ⟨hy,hy'⟩
    rw [hflat]
    linarith only [hy,hi]
  refine ⟨?_,?_,?_⟩
  · intro y hy _ hy'
    rw [he.M0]
    exact hu _ _ hy.1 hy'
  · intro g hg y hy
    rcases hg with rfl|rfl
    · linarith only [hy.1,hy.2]
    have hmem : y/σ ∈ Icc (0 : ℝ) 1 :=
      ⟨(div_pos hy.1 sigma_pos).le,(div_le_iff₀ sigma_pos).mpr
        (by linarith only [sigma_pos,hy.2])⟩
    rw [he.Z0 _ hmem]
    exact hu _ _ hy.1 (by linarith only [sigma_pos,hy.2])
  · intro x _ hx y hy _ hy'
    rw [he.Z0 x ⟨hx.1,hx.2.trans (by norm_num)⟩]
    exact hu _ _ hy.1 (hy'.le.trans
      (mul_le_of_le_one_right sigma_pos.le (hx.2.trans (by norm_num))))

end WeightedHilbert.Tab
