import WeightedHilbert.RateTravel
import WeightedHilbert.ProfileBlock

/-!
# The block form of the entrance loss

This gives the block sum of Section 11.1 with the minimum over the
whole marked string. Outside observers include the immediate neighbors,
even when their index difference from a target is less than 43.
-/
noncomputable section
namespace WeightedHilbert.RateTravel
open Strings Profile Finset
open scoped Classical

variable {n m : ℕ} {b x : Fin n → ℝ} {j : Fin n} {δ a : ℝ} {f : Tab.Data.Files}

lemma block_order (R : Block b) : R.first ≤ R.last := by
  have := R.count
  have := R.range
  omega

/-- Distance to the nearest site in the marked block. -/
def blockDist (x : Fin n → ℝ) (j : Fin n) (R : Block b) : ℝ :=
  (Icc R.first R.last).inf' ⟨R.first,mem_Icc.mpr ⟨le_rfl,block_order R⟩⟩
    (fun i => |x i - x j|)

def blockTerm (x b : Fin n → ℝ) (u : Fin n → ℂ) (j : Fin n) (R : Block b) : ℝ :=
  if j < R.first ∨ R.last < j then
    Profile.sizeOf b u j * b j * b R.first ^ 3 / blockDist x j R ^ 4
  else 0

def blockTravel (x b : Fin n → ℝ) (u : Fin n → ℂ) : ℝ :=
  ∑ R : Block b, ∑ j, blockTerm x b u j R

def entrySite (j : Fin n) (R : Block b) : Fin n :=
  if j < R.first then R.first else R.last

lemma entry_bounds (j : Fin n) (R : Block b) :
    R.first ≤ entrySite j R ∧ entrySite j R ≤ R.last := by
  unfold entrySite
  split <;> simp [block_order R]

lemma entry_injective (hb : ∀ i, 0 < b i) (j : Fin n) :
    Function.Injective (entrySite (b := b) j) := by
  intro R S he
  obtain ⟨hl,hr⟩ := entry_bounds j R
  obtain ⟨hl',hr'⟩ := entry_bounds j S
  have hc := R.count
  let I : Fin R.len := ⟨(entrySite j R).val-R.first.val,by omega⟩
  have hi : R.site I = entrySite j R := Fin.ext (by rw [R.val]; dsimp [I]; omega)
  exact R.unique hb S I (by rwa [hi,he]) (by rwa [hi,he])

theorem blockDist_eq (hx : StrictMono x) (R : Block b) (h : j < R.first ∨ R.last < j) :
    blockDist x j R = |x (entrySite j R) - x j| := by
  unfold blockDist
  apply le_antisymm
  · exact inf'_le _ (mem_Icc.mpr (entry_bounds j R))
  refine le_inf' _ _ (fun i hi => ?_)
  obtain ⟨hl,hr⟩ := mem_Icc.mp hi
  rcases h with hj|hj
  · rw [entrySite,if_pos hj,abs_of_pos (sub_pos.mpr (hx hj)),
      abs_of_pos (sub_pos.mpr (hx (hj.trans_le hl)))]
    exact sub_le_sub_right (hx.monotone hl) _
  · rw [entrySite,if_neg (not_lt.mpr ((block_order R).trans hj.le)),
      abs_sub_comm (x R.last),abs_sub_comm (x i),abs_of_pos (sub_pos.mpr (hx hj)),
      abs_of_pos (sub_pos.mpr (hx (hr.trans_lt hj)))]
    exact sub_le_sub_left (hx.monotone hr) _

lemma entry_cost (R : Block b) (h : j < R.first ∨ R.last < j) (x : Fin n → ℝ) (δ : ℝ) :
    cost x b (entranceR b δ) (entranceL b δ) j (entrySite j R) =
      δ * b (entrySite j R)^3 / |x (entrySite j R)-x j|^4 := by
  have hact (i : Fin n) (hl : R.first ≤ i) (hr : i ≤ R.last) : ActiveBlock b i :=
    ⟨R.len,R.active,R.first,R.last,R.range.1,R.range.2,hl,hr,R.count,R.lower,R.upper,R.inside⟩
  rcases h with hj|hj
  · rw [entrySite,if_pos hj,cost,if_pos hj,entranceR,
      if_pos ⟨R.lower,hact _ le_rfl (block_order R)⟩]
  · rw [entrySite,if_neg (not_lt.mpr ((block_order R).trans hj.le)),
      cost,if_neg hj.not_gt,if_pos hj,entranceL,if_pos ⟨R.upper,hact _ (block_order R) le_rfl⟩]

theorem blockTerm_le (hx : StrictMono x) (hb : ∀ i, 0 < b i) (hδ : 0 ≤ δ)
    (u : Fin n → ℂ) (j : Fin n) (R : Block b) :
    δ * blockTerm x b u j R ≤ stretch^3 * mass u j *
      cost x b (entranceR b δ) (entranceL b δ) j (entrySite j R) := by
  have hp := stretch_pos
  have hm := mass_nonneg u j
  unfold blockTerm
  split
  next h =>
    have hf : b R.first ≤ stretch * b (entrySite j R) := by
      have ho := entry_bounds j R
      have hn := R.active
      have hc := R.count
      exact (ratios_inside R.inside le_rfl ho.2 ho.1).2.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16/15)
          (show (entrySite j R).val - R.first.val ≤ 42 by omega)) (hb _).le)
    rw [Profile.sizeOf,div_mul_cancel₀ _ (hb j).ne',blockDist_eq hx R h,entry_cost R h,
      ← mul_div_assoc,← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb _).le hf 3) hm) hδ).trans_eq (by ring)
  next =>
    rw [mul_zero]
    exact mul_nonneg (by positivity) (cost_nonneg hb hδ x j _)

theorem blockTravel_le (hx : StrictMono x) (hb : ∀ i, 0 < b i) (hδ : 0 ≤ δ)
    (u : Fin n → ℂ) :
    δ * blockTravel x b u ≤ stretch^3 *
      ∑ j, mass u j * ∑ i, cost x b (entranceR b δ) (entranceL b δ) j i := by
  rw [blockTravel,sum_comm,mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum]
  refine (sum_le_sum fun R _ => blockTerm_le hx hb hδ u j R).trans ?_
  rw [← mul_sum,← mul_assoc]
  have hp := stretch_pos
  have hm := mass_nonneg u j
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sum_image (f := cost x b (entranceR b δ) (entranceL b δ) j) (entry_injective hb j).injOn]
  exact sum_le_univ_sum_of_nonneg (cost_nonneg hb hδ x j)

def blockConstant (a : ℝ) := stretch^3 * (2 * Real.pi) / margin a

theorem blockConstant_pos (ha : TestPoint a) : 0 < blockConstant a := by
  have hp := stretch_pos
  have hm := margin_pos ha
  unfold blockConstant
  positivity

theorem blockTravel_bound (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (ha : TestPoint a) (hn : 1 ≤ n) (hx : StrictMono x) (hb : Nearest x b)
    (hc : ClosedGaps n x b) (u : Fin n → ℂ) :
    blockTravel x b u ≤ blockConstant a * (envelope a * W b u - energy x (mass u) 0) := by
  have hm := margin_pos ha
  have reg := enhanced_of_checks ha hr ht
  have tab := (Tab.Data.sound ht ha).2.2.increase ha.le_envelope
  obtain ⟨r,l,p,q,tests,both⟩ := extra_tests hm.le (Boundary.M₂_nonneg ha) reg tab hn hx hb hc
  have he := energy_extra hx hb.toAdmissible tests both (mass_nonneg u)
    (entropy_integrable phaseIdentity phaseMaximum hx.injective (mass_nonneg u) le_rfl)
  have hs := stretch_pos
  apply (mul_le_mul_iff_right₀ hm).mp
  refine (blockTravel_le hx hb.pos hm.le u).trans ?_
  refine (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ stretch^3)).trans_eq ?_
  rw [blockConstant,W]
  field_simp

/-- The block estimate for the original absolute form. The distances in
the left side are computed after closing all gaps. -/
theorem crossloss_blocks (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {x b : Fin n → ℝ}, 1 ≤ n → StrictMono x →
      Nearest x b → ∀ u : Fin n → ℂ,
      ∃ y : Fin n → ℝ, StrictMono y ∧ Nearest y b ∧ ClosedGaps n y b ∧
        energy x (mass u) 0 ≤ energy y (mass u) 0 ∧
        blockTravel y b u ≤ C * (answer * W b u - |H x u|) := by
  obtain ⟨a,h⟩ := crossing_exists
  refine ⟨blockConstant a,blockConstant_pos h.test,?_⟩
  intro n x b hn hx hb u
  obtain ⟨y,hy,hyb,hc,he⟩ :=
    Compression.exists_closed phaseIdentity phaseMaximum hx hb (mass_nonneg u)
  refine ⟨y,hy,hyb,hc,he,?_⟩
  rw [← h.at_min]
  refine (blockTravel_bound hr ht h.test hn hy hyb hc u).trans ?_
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left ((abs_H_le_energy phaseIdentity phaseMaximum hx.injective u).trans he) _)
    (blockConstant_pos h.test).le

end WeightedHilbert.RateTravel
