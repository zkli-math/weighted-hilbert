import WeightedHilbert.RateReception

/-!
# Controlling the incoming density by a single site

The integral budget for the price suffices to get a lower bound for the
stopping probability on a large part of the test interval. Where the
price is large we charge a small multiple of its normalized integral.
The argument applies to every site of the full shortened list.
-/
noncomputable section
open MeasureTheory Filter Finset
namespace WeightedHilbert.Bearing.Inter
open Gap Stopping

variable {n : ℕ} {y b : Fin n → ℝ} {u : Fin n → ℂ} {a μ : ℝ}
  (p : Plan y b u a) (i : Fin n)

def normalized (z : ℝ) := b i * (p.cost i z / (z-p.y i)^2)

lemma cost_nn : ∀ᵐ z, 0 ≤ p.cost i z := by
  filter_upwards [p.subprob] with z hz
  have h := (single_le_sum (f := fun j => Real.exp (-p.cost j z))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ i)).trans hz
  exact neg_nonpos.mp (Real.exp_le_one_iff.mp h)

lemma normalized_nn : ∀ᵐ z, 0 ≤ normalized p i z := by
  filter_upwards [cost_nn p i] with z hz
  exact mul_nonneg (p.spaced.pos i).le (div_nonneg hz (sq_nonneg _))

lemma normalized_int : Integrable (normalized p i) :=
  (cost_integral p.mono p.spaced.pos p.use.goodR p.use.goodL i).1.const_mul (b i)

lemma price_budget (h : Crossing a μ) : (∫ z, normalized p i z) ≤ 32 := by
  have hs := (site_bound p.mono p.spaced.toAdmissible p.use i).trans (p.use.budget i)
  have hm : μ ≤ 4 := h.digits.2.le.trans (by norm_num [Pencil.L,Pencil.ε])
  rw [h.at_min] at hs
  unfold normalized
  rw [integral_const_mul]
  refine hs.trans ?_
  linarith only [Real.pi_lt_four,mul_le_mul_of_nonneg_left hm Real.pi_pos.le]

lemma density_error : ∀ᵐ z, density p.y (mass u) z * Real.exp (-p.cost i z) ≤
    2 * (p.err z + pole p.y (mass u) i z) := by
  filter_upwards [p.subprob] with z hz
  let d (j : Fin n) := pole p.y (mass u) j z
  let c (j : Fin n) := p.cost j z
  let S := ∑ j, d j
  have hd (j) : 0 ≤ d j := div_nonneg (mass_nonneg _ _) (sq_nonneg _)
  have hS : 0 ≤ S := sum_nonneg fun j _ => hd j
  have hq := (Real.exp_pos (-c i)).le
  have h₁ : (√(d i) - √S * √(Real.exp (-c i)))^2 ≤ p.err z := by
    rw [p.point]
    exact (single_le_sum (f := fun j => (√(d j)-√S * √(Real.exp (-c j)))^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans (sum_error d c hd hz)
  have h₂ : (√S * √(Real.exp (-c i)))^2 = S * Real.exp (-c i) := by
    rw [mul_pow,Real.sq_sqrt hS,Real.sq_sqrt hq]
  change S * Real.exp (-c i) ≤ 2 * (p.err z + d i)
  linarith only [h₁,h₂,Real.sq_sqrt (hd i),sq_nonneg (2*√(d i)-√S * √(Real.exp (-c i)))]

lemma price_local {z : ℝ} (hl : Rate.Localized p.y b i z) (hc : 0 ≤ p.cost i z) :
    p.cost i z ≤ b i * normalized p i z := by
  have hi := p.spaced.pos i
  have hz : 0 < z-p.y i := by linarith only [hl.1,hi]
  have hsq := pow_le_pow_left₀ hz.le (show z-p.y i ≤ b i by linarith only [hl.2,hi]) 2
  unfold normalized
  rw [← mul_assoc, ← sq, ← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hsq hc).trans_eq (mul_comm _ _)

def testCost (T : ℝ) (z : ℝ) := p.err z + T/10^7 * normalized p i z

lemma testCost_int (T : ℝ) : Integrable (testCost p i T) :=
  p.err_int.add ((normalized_int p i).const_mul _)

lemma testCost_nn {T : ℝ} (hT : 0 ≤ T) : ∀ᵐ z, 0 ≤ testCost p i T z := by
  filter_upwards [p.err_nonneg,normalized_nn p i] with z he hn
  exact add_nonneg he (mul_nonneg (by positivity) hn)

lemma testCost_le (h : Crossing a μ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ z in Rate.band y b i, testCost p i T z) ≤ Rate.raw p i + T/10^7 * 32 := by
  have he := setIntegral_le_integral (s := Rate.band y b i) (normalized_int p i) (normalized_nn p i)
  unfold Rate.raw testCost
  rw [integral_add p.err_int.integrableOn
    ((normalized_int p i).integrableOn.const_mul _),integral_const_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (he.trans (price_budget p i h))
    (by positivity)) _

/-- A lower bound on b times the density throughout the small interval
gives a bound in terms of the local mass and the local entropy loss. -/
theorem reverse_point (h : Crossing a μ) (hy : p.y = y) {U : ℝ} (hU : 0 ≤ U)
    (hs : ∀ z, Rate.Localized y b i z → U ≤ b i * density y (mass u) z) :
    Real.exp (-100000) * U ≤ 10^6 * (Rate.raw p i + Profile.sizeOf b u i) := by
  let T := Real.exp (-100000) * U
  have hT : 0 ≤ T := mul_nonneg (Real.exp_pos _).le hU
  have hi := p.spaced.pos i
  have hw := Profile.size_nonneg p.spaced.pos u i
  have h₁ : T ≤ 80000 * (∫ z in Rate.band y b i, testCost p i T z)
      + 24 * Profile.sizeOf b u i := by
    apply Profile.from_interval (testCost_int p i T) (testCost_nn p i hT) (lt_add_of_pos_right _ hi)
    filter_upwards [p.err_nonneg,cost_nn p i,density_error p i,normalized_nn p i]
      with z he hc hd hn
    intro hz
    rw [add_sub_cancel_left] at hz ⊢
    rw [Profile.zone,Set.mem_Icc,le_div_iff₀ hi,div_le_iff₀ hi] at hz
    have hl : Rate.Localized y b i z := hz
    have hl' : Rate.Localized p.y b i z := hy.symm ▸ hl
    unfold testCost
    rcases le_total (p.cost i z) 100000 with hp|hp
    · have hs' : U ≤ b i * density p.y (mass u) z := by rw [hy]; exact hs z hl
      have hq := Real.exp_le_exp.mpr (neg_le_neg hp)
      have ht : T ≤ b i * (density p.y (mass u) z * Real.exp (-p.cost i z)) := by
        rw [← mul_assoc,mul_comm _ (Real.exp _)]
        exact mul_le_mul hq hs' hU (Real.exp_pos _).le
      linarith only [ht,mul_le_mul_of_nonneg_left hd hi.le,(Rate.main_pole p.spaced.toAdmissible hl' u).2,
        mul_nonneg hi.le he,mul_nonneg hi.le (mul_nonneg hT hn)]
    · have ht := hp.trans (price_local p i hl' hc)
      linarith only [mul_le_mul_of_nonneg_left ht hT,hT,mul_nonneg hi.le he,hw]
  change T ≤ _
  linarith only [h₁,testCost_le p i h hT,hw,Rate.raw_nn p i]

end WeightedHilbert.Bearing.Inter
