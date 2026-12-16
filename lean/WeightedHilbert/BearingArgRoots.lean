import WeightedHilbert.BearingArgCollection

/-!
# The reflected logarithm of a normalized Cauchy sum

The denominator factor at the distinguished site has zero reflected
contribution. The regular value of the numerator there is the residue
times the product of the remaining denominator factors.
-/
noncomputable section
open MeasureTheory Set ComplexConjugate Filter Topology
open scoped BigOperators Classical
namespace WeightedHilbert.Bearing

namespace Argument
open Real LogIntegral

def paired (g : ℂ → ℂ) (a w : ℝ) : ℝ :=
  (log (Complex.normSq (g ((a+w:ℝ):ℂ))) - log (Complex.normSq (g ((a+-w:ℝ):ℂ)))) / w

lemma pairLog_zero (w : ℝ) : pairLog 0 w = 0 := by
  simp [pairLog]

variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma ae_both (b : ι → ℂ) :
    ∀ᵐ w : ℝ, (∀ i, (w:ℂ)+b i ≠ 0) ∧ (∀ i, ((-w:ℝ):ℂ)+b i ≠ 0) := by
  filter_upwards [LogIntegral.ae_off b,LogIntegral.ae_off (fun i => -b i)] with w h h'
  constructor
  · intro i he
    exact h' i (eq_neg_of_add_eq_zero_left he)
  · intro i he
    rw [Complex.ofReal_neg] at he
    exact h i (neg_injective (eq_neg_of_add_eq_zero_left he))

lemma log_product {X Y Z : ℂ} (hX : X ≠ 0) (hY : Y ≠ 0) (he : X = Z * Y) :
    log (Complex.normSq X) = log (Complex.normSq Z) + log (Complex.normSq Y) := by
  have hZ : Z ≠ 0 := fun hz => hX (he.trans (by rw [hz,zero_mul]))
  rw [he,Complex.normSq_mul,Real.log_mul (Complex.normSq_pos.mpr hZ).ne'
    (Complex.normSq_pos.mpr hY).ne']

lemma paired_ae {a : ℝ} {b : ι → ℂ} {c : κ → ℂ} {g : ℂ → ℂ}
    (he : ∀ w : ℝ, (∀ k, (w:ℂ)+c k ≠ 0) →
      (∏ i, ((w:ℂ)+b i)) = g ((a+w:ℝ):ℂ) * ∏ k, ((w:ℂ)+c k)) :
    (fun w => collect Finset.univ b w - collect Finset.univ c w) =ᵐ[volume] paired g a := by
  filter_upwards [ae_both b,ae_both c] with w hb hc
  have hx (w : ℝ) (hb : ∀ i, (w:ℂ)+b i ≠ 0) (hc : ∀ i, (w:ℂ)+c i ≠ 0) :=
    log_product (Finset.prod_ne_zero_iff.mpr (fun i _ => hb i))
      (Finset.prod_ne_zero_iff.mpr (fun i _ => hc i)) (he w hc)
  rw [collect_logs (fun i _ => hb.1 i) (fun i _ => hb.2 i),
    collect_logs (fun i _ => hc.1 i) (fun i _ => hc.2 i),hx _ hb.1 hc.1,
    hx _ hb.2 hc.2,paired]
  ring

lemma eval_at (x : ι → ℝ) (u : ι → ℂ) (j : ι) :
    (numerator x u).eval (x j:ℂ) =
      Complex.I * u j * ∏ i ∈ Finset.univ.erase j, ((x j:ℂ) - x i) := by
  rw [numerator,lowerTerms,Polynomial.eval_add,denom_eval,Polynomial.eval_finset_sum,
    Finset.prod_eq_zero (Finset.mem_univ j) (sub_self (x j:ℂ)),zero_add,
    Finset.sum_eq_single j]
  · rw [Polynomial.eval_mul,Polynomial.eval_C,denom_eval]
  · intro i _ hi
    rw [Polynomial.eval_mul,denom_eval,
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hi,Finset.mem_univ j⟩)
        (sub_self (x j:ℂ)),mul_zero]
  · simp

variable {x : ι → ℝ} {u : ι → ℂ}

lemma root_halfplane (hm : (numerator x u).Monic)
    (hf : ∀ z : ℂ, 0 < z.im → cauchy x u 1 z ≠ 0)
    (j : (numerator x u).roots) : (j:ℂ).im ≤ 0 := by
  by_contra! h
  have hn (i : ι) : (j:ℂ) ≠ x i := fun he => by
    rw [he,Complex.ofReal_im] at h
    exact lt_irrefl _ h
  have he : (numerator x u).eval (j:ℂ) = 0 :=
    (Polynomial.mem_roots hm.ne_zero).mp (Multiset.coe_mem (x := j))
  rw [numerator_eval x u j hn] at he
  exact mul_ne_zero (hf _ h) (Finset.prod_ne_zero_iff.mpr
    (fun i _ => sub_ne_zero.mpr (hn i))) he

lemma shifted_evaluation (hm : (numerator x u).Monic) (a w : ℝ)
    (hc : ∀ i, (w:ℂ)+((a:ℂ)-x i) ≠ 0) :
    (∏ j : (numerator x u).roots, ((w:ℂ)+((a:ℂ)-(j:ℂ)))) =
      cauchy x u 1 ((a+w:ℝ):ℂ) * ∏ i, ((w:ℂ)+((a:ℂ)-x i)) := by
  have ht (z : ℂ) : (w:ℂ)+((a:ℂ)-z) = ((a+w:ℝ):ℂ)-z := by
    rw [Complex.ofReal_add]
    ring
  simp_rw [ht]
  rw [← eval_monic_prod_roots hm,numerator_eval x u _ (fun i =>
    sub_ne_zero.mp (by rw [← ht]; exact hc i))]

/-- A normalized rational function with a simple real pole at x j. -/
theorem normalized_phase (hx : Function.Injective x)
    (hf : ∀ z : ℂ, 0 < z.im → cauchy x u 1 z ≠ 0) {j : ι} (hj : u j ≠ 0) :
    Integrable (paired (cauchy x u 1) (x j)) ∧
      cis ((∫ w, paired (cauchy x u 1) (x j) w)/(4*π)) =
        Complex.I * conj (unit (Complex.I * u j)) := by
  letI : Nonempty ι := ⟨j⟩
  let P := numerator x u
  let b : P.roots → ℂ := fun k => (x j:ℂ) - (k:ℂ)
  let c : ι → ℂ := fun i => (x j:ℂ) - x i
  obtain ⟨hm,hd,_⟩ := numerator_data x u
  have hb (k : P.roots) (_ : k ∈ Finset.univ) : 0 ≤ (b k).im := by
    rw [show b k = (x j:ℂ) - (k:ℂ) from rfl,Complex.sub_im,Complex.ofReal_im]
    exact sub_nonneg.mpr (root_halfplane hm hf k)
  have hc (i : ι) (hi : i ∈ Finset.univ.erase j) : c i ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_injective.ne (hx.ne (Finset.mem_erase.mp hi).1.symm))
  have hc' (i : ι) (_ : i ∈ Finset.univ.erase j) : 0 ≤ (c i).im := by simp [c]
  have hcard : (Finset.univ : Finset P.roots).card = (Finset.univ.erase j).card + 1 := by
    have hh : P.roots.card = Fintype.card ι :=
      (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P)).trans hd
    rw [Finset.card_univ,Multiset.card_coe,hh,Finset.card_erase_add_one (Finset.mem_univ j),
      Finset.card_univ]
  have hp : ∏ k, b k = Complex.I * u j * ∏ i ∈ Finset.univ.erase j, c i := by
    exact (eval_monic_prod_roots hm (x j)).symm.trans (eval_at x u j)
  obtain ⟨hi,he⟩ := collect_difference hc hb hc' (mul_ne_zero Complex.I_ne_zero hj) hcard hp
  have heq : (fun w => collect Finset.univ b w - collect (Finset.univ.erase j) c w) =ᵐ[volume]
      paired (cauchy x u 1) (x j) := by
    refine EventuallyEq.trans ?_ (paired_ae (a := x j) (b := b) (c := c)
      (fun w => shifted_evaluation hm (x j) w))
    refine Eventually.of_forall fun w => congrArg (collect Finset.univ b w - ·) ?_
    exact Finset.sum_erase _ (f := fun i => pairLog (c i) w) (by simp [c,pairLog_zero] : pairLog (c j) w = 0)
  exact ⟨hi.congr heq,by rw [← integral_congr_ae heq]; exact he⟩

end Argument

end WeightedHilbert.Bearing
