import WeightedHilbert.BearingEntropy
/-!
# An allowance for all the errors on a row

The total of these nonnegative allowances is bounded by the original
deficit plus the price of deforming the progressions. Using an explicit
formula for the allowances lets each row choose its own uncovered set.
-/
noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace WeightedHilbert.Bearing
open Profile

variable {n : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {s : Finset (Block b)}
    {a μ C : ℝ} {B : Block b}

def net (x b : Fin n → ℝ) (u : Fin n → ℂ) (μ : ℝ) (i : Fin n) :=
  μ * (mass u i/b i) - mass u i * (cauchy x u 0 (x i) / u i).re

def loss (x : Fin n → ℝ) (u : Fin n → ℂ) (s : Finset (Block b)) (a : ℝ)
    (B : Block b) (i : Fin B.len) :=
  cost (x (B.site i)) (mass u (B.site i)) (logPart x u 0 (B.site i)) (bill x s B a i)

def allowance (x : Fin n → ℝ) (u : Fin n → ℂ) (s : Finset (Block b)) (a μ C : ℝ)
    (B : Block b) (i : Fin B.len) :=
  (∫ z, delta x u (B.site i) (bill x s B a i) z) +
    2*Real.pi*net x b u μ (B.site i) + C * (B.weights u i * chargeB x s B)

def reserve (x : Fin n → ℝ) (u : Fin n → ℂ) (s : Finset (Block b)) (a μ C : ℝ)
    (B : Block b) := ∑ i, allowance x u s a μ C B i

lemma loss_nn (x : Fin n → ℝ) (u : Fin n → ℂ) (s : Finset (Block b)) (a : ℝ)
    (B : Block b) (i : Fin B.len) : 0 ≤ loss x u s a B i :=
  cost_nonneg (mass_nonneg u _) _ _ _

lemma net_total (hb : ∀ i, 0 < b i) (hs : Selected x b u s) (μ : ℝ) :
    (∑ B ∈ s, ∑ i, net x b u μ (B.site i)) = defect x b u μ := by
  rw [retained_sum hb hs (net x b u μ) (by intro i hi; simp [net,mass,hi])]
  unfold net defect W weight
  rw [sum_sub_distrib,← mul_sum,Phase.sum_weighted_regular,zero_mul,add_zero]

lemma integral_loss (hc : Crossing a μ) (hx : StrictMono x) (hb : ∀ i, 0 < b i)
    (hs : Selected x b u s) (hmax : IsPhaseMax x 0 u)
    (hp : ∀ B ∈ s, ∀ i, Paid (x (B.site i)) (bill x s B a i)) :
    (∑ B ∈ s, ∑ i, ∫ z, delta x u (B.site i) (bill x s B a i) z) ≤ 0 := by
  have hi (B : Block b) (hB : B ∈ s) (i : Fin B.len) (_ : i ∈ univ) :=
    (delta_integral hx hmax (hs.nonzero hb hB i) (hp B hB i)).1
  have hj (B : Block b) (hB : B ∈ s) := integrable_finset_sum univ (hi B hB)
  have h := integral_nonpos_of_ae (delta_sum hc hx hb hs)
  rw [integral_finset_sum s hj] at h
  refine le_trans (le_of_eq (sum_congr rfl fun B hB => ?_)) h
  exact (integral_finset_sum univ (hi B hB)).symm

theorem reserve_total (hc : Crossing a μ) (hx : StrictMono x) (hb : ∀ i, 0 < b i)
    (hs : Selected x b u s) (hmax : IsPhaseMax x 0 u)
    (hp : ∀ B ∈ s, ∀ i, Paid (x (B.site i)) (bill x s B a i)) (C : ℝ) :
    (∑ B ∈ s, reserve x u s a μ C B) ≤ 2*Real.pi*defect x b u μ +
      C * (∑ B ∈ s, weightB u B * chargeB x s B) := by
  have he := integral_loss hc hx hb hs hmax hp
  unfold reserve allowance weightB
  simp_rw [sum_add_distrib,← mul_sum]
  simp_rw [← sum_mul]
  rw [net_total hb hs μ]
  exact add_le_add (add_le_of_nonpos_left he) le_rfl

lemma allowance_lower (hx : StrictMono x) (hb : ∀ i, 0 < b i)
    (hs : Selected x b u s) (hmax : IsPhaseMax x 0 u) (hB : B ∈ s)
    (i : Fin B.len) {g : ℝ} (hg : 0 ≤ g)
    (hp : Paid (x (B.site i)) (bill x s B a i))
    (hq : b (B.site i) * price (x (B.site i)) (bill x s B a i) + g
           ≤ 2*Real.pi*μ + C*chargeB x s B) :
    loss x u s a B i + weightB u B * g / 1000 ≤ allowance x u s a μ C B i := by
  have hw : 0 ≤ B.weights u i := div_nonneg (mass_nonneg u _) (hb _).le
  have hs₁ := mul_le_mul_of_nonneg_left hq hw
  have hs₂ := mul_le_mul_of_nonneg_right (hs.lower B hB i) hg
  have he : B.weights u i * b (B.site i) = mass u (B.site i) := div_mul_cancel₀ _ (hb _).ne'
  rw [mul_add,← mul_assoc,he] at hs₁
  rw [allowance, (delta_integral hx hmax (hs.nonzero hb hB i) hp).2]
  unfold net loss
  change _ + _ ≤ _ + 2*Real.pi*(μ*B.weights u i - _) + _
  linarith only [hs₁,hs₂]

end WeightedHilbert.Bearing
