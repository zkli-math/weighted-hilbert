import WeightedHilbert.BearingArgFactor

/-!
# The reflected contributions of finitely many factors

The exponential turns the sum of integral contributions into a product of
unit complex numbers. One extra numerator factor gives the factor i.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators Classical
namespace WeightedHilbert.Bearing

namespace Argument
open Real
variable {ι κ : Type}

lemma cis_sum (s : Finset ι) (a : ι → ℝ) :
    cis (∑ i ∈ s, a i) = ∏ i ∈ s, cis (a i) := by
  simp only [cis,Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

lemma cis_sub (a b : ℝ) : cis (a-b) = cis a / cis b := by
  simp only [cis,Complex.ofReal_sub,sub_mul,Complex.exp_sub]

lemma unit_mul (a b : ℂ) : unit (a*b) = unit a * unit b := by
  rw [unit,unit,unit,norm_mul,Complex.ofReal_mul,div_mul_div_comm]

lemma unit_div (a b : ℂ) : unit (a/b) = unit a / unit b := by
  rw [unit,unit,unit,norm_div,Complex.ofReal_div,div_div_div_comm]

lemma unit_real {t : ℝ} (ht : 0 < t) : unit t = 1 := by
  rw [unit,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,
    div_self (Complex.ofReal_ne_zero.mpr ht.ne')]

lemma unit_ne {z : ℂ} (hz : z ≠ 0) : unit z ≠ 0 :=
  div_ne_zero hz (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

lemma unit_conj {z : ℂ} (hz : z ≠ 0) : unit z * conj (unit z) = 1 := by
  have he : ‖unit z‖ = 1 := by
    rw [unit,norm_div,Complex.norm_real,norm_norm,div_self (norm_ne_zero_iff.mpr hz)]
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,he,one_pow,Complex.ofReal_one]

lemma unit_prod (s : Finset ι) (b : ι → ℂ) : unit (∏ i ∈ s, b i) = ∏ i ∈ s, unit (b i) := by
  induction s using Finset.induction_on with
  | empty => simp [unit]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,unit_mul,ih]

def collect (s : Finset ι) (b : ι → ℂ) (w : ℝ) : ℝ := ∑ i ∈ s, pairLog (b i) w

lemma collect_phase {s : Finset ι} {b : ι → ℂ}
    (hb : ∀ i ∈ s, b i ≠ 0) (him : ∀ i ∈ s, 0 ≤ (b i).im) :
    Integrable (collect s b) ∧
    cis ((∫ w, collect s b w)/(4*π)) = Complex.I ^ s.card * conj (unit (∏ i ∈ s, b i)) := by
  have hi (i) (ha : i ∈ s) : Integrable (pairLog (b i)) := (pairLog_integral (hb i ha)).1
  refine ⟨integrable_finset_sum _ hi,?_⟩
  unfold collect
  rw [integral_finset_sum _ hi,Finset.sum_div,cis_sum]
  have he := Finset.prod_congr (s₂ := s) rfl (fun i hi => pairLog_phase (hb i hi) (him i hi))
  rw [he,Finset.prod_mul_distrib,Finset.prod_const,unit_prod,map_prod]

lemma collect_difference {s : Finset ι} {t : Finset κ} {b : ι → ℂ} {c : κ → ℂ} {v : ℂ}
    (hc : ∀ j ∈ t, c j ≠ 0) (hb : ∀ i ∈ s, 0 ≤ (b i).im)
    (hd : ∀ j ∈ t, 0 ≤ (c j).im) (hne : v ≠ 0)
    (hk : s.card = t.card + 1) (hp : ∏ i ∈ s, b i = v * ∏ j ∈ t, c j) :
    Integrable (fun w => collect s b w - collect t c w) ∧
      cis ((∫ w, collect s b w - collect t c w)/(4*π)) = Complex.I * conj (unit v) := by
  have hcp := Finset.prod_ne_zero_iff.mpr hc
  have hbp : (∏ i ∈ s, b i) ≠ 0 := hp.symm ▸ mul_ne_zero hne hcp
  obtain ⟨hi,he⟩ := collect_phase (Finset.prod_ne_zero_iff.mp hbp) hb
  obtain ⟨hj,hf⟩ := collect_phase hc hd
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,sub_div,cis_sub,he,hf,hk,hp,unit_mul,map_mul,pow_succ]
  have hh : Complex.I ^ t.card * conj (unit (∏ j ∈ t, c j)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) ((map_ne_zero _).mpr (unit_ne hcp))
  rw [div_eq_iff hh]
  ring

lemma collect_logs {s : Finset ι} {b : ι → ℂ} {w : ℝ}
    (hp : ∀ i ∈ s, (w:ℂ) + b i ≠ 0) (hm : ∀ i ∈ s, ((-w:ℝ):ℂ) + b i ≠ 0) :
    collect s b w =
      (log (Complex.normSq (∏ i ∈ s, ((w:ℂ) + b i))) -
       log (Complex.normSq (∏ i ∈ s, (((-w:ℝ):ℂ) + b i)))) / w := by
  have h₁ (i) (hi : i ∈ s) := (Complex.normSq_pos.mpr (hp i hi)).ne'
  have h₂ (i) (hi : i ∈ s) := (Complex.normSq_pos.mpr (hm i hi)).ne'
  rw [map_prod,map_prod,log_prod _ _ h₁,log_prod _ _ h₂,← Finset.sum_sub_distrib,Finset.sum_div]
  rfl

end Argument

end WeightedHilbert.Bearing
