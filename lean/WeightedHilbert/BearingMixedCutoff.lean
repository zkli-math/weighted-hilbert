import WeightedHilbert.BearingMixedDiff
import WeightedHilbert.BearingMixedProfile

/-!
# Passing cutoffs for an exterior pair

For a site left of both observers the frozen cutoff belongs to p.
For a site on their right it belongs to q. The difference from the
cutoff at an intermediate observer lies in a window of length (q-p)/2.
-/
noncomputable section
open Set MeasureTheory Filter
namespace WeightedHilbert.Bearing.Mixed
variable {k : ℕ} {a μ p q s z d x h : ℝ} {A : Row k} {f : ℝ → ℝ}

lemma closer_left (h : x < p) : |z-x| < |z-p| ↔ z < (x+p)/2 := by
  constructor
  · intro ht
    rcases (lt_abs.mp ht) with h₁|h₁ <;> linarith [le_abs_self (z-x)]
  · intro ht
    rw [abs_of_neg (show z-p < 0 by linarith),abs_lt]
    constructor <;> linarith

lemma closer_right (h : p < x) : |z-x| < |z-p| ↔ (x+p)/2 < z := by
  constructor
  · intro ht
    rcases (lt_abs.mp ht) with h₁|h₁ <;> linarith [neg_le_abs (z-x)]
  · intro ht
    rw [abs_of_pos (show 0 < z-p by linarith),abs_lt]
    constructor <;> linarith

def pass (x p : ℝ) (f : ℝ → ℝ) (z : ℝ) := if |z-x| < |z-p| then f z else 0

def fixed (x p q : ℝ) (f : ℝ → ℝ) := near p q (pass x p f) (pass x q f)

lemma fixed_left (hpq : p < q) (hx : x < p) : fixed x p q f = pass x p f := by
  funext z
  unfold fixed near pass
  simp only [closer_left hx,closer_left (hx.trans hpq)]
  split_ifs <;> first | rfl | linarith

lemma fixed_right (hpq : p < q) (hx : q < x) : fixed x p q f = pass x q f := by
  funext z
  unfold fixed near pass
  simp only [closer_right hx,closer_right (hpq.trans hx)]
  split_ifs <;> first | rfl | linarith

lemma fixed_support (hpq : p < q) (hd : 0 < d) (hx : x + d ≤ p ∨ q + d ≤ x)
    (hs : s ∈ Icc p q) : supported d s (fixed x p q f) := by
  intro z hz
  rcases hx with hx|hx
  · rw [fixed_left hpq (by linarith),pass] at hz
    split_ifs at hz with h
    · rw [closer_left (by linarith : x < p)] at h
      linarith [neg_le_abs (z-s),hs.1]
    · exact (hz rfl).elim
  · rw [fixed_right hpq (by linarith),pass] at hz
    split_ifs at hz with h
    · rw [closer_right (by linarith : q < x)] at h
      linarith [le_abs_self (z-s),hs.2]
    · exact (hz rfl).elim

def window (x p q : ℝ) := Icc ((x+p)/2) ((x+q)/2)

lemma fixed_change (hpq : p < q) (hd : 0 < d) (hx : x + d ≤ p ∨ q + d ≤ x)
    (hs : s ∈ Icc p q) :
    fixed x p q f z = pass x s f z ∨
      z ∈ window x p q ∧ d/2 ≤ |z-s| ∧ d/2 ≤ |z-x| ∧
        fixed x p q f z = 0 ∧ pass x s f z = f z := by
  obtain ⟨hs₁,hs₂⟩ := hs
  rcases hx with hx|hx
  · simp only [fixed_left hpq (show x < p by linarith),pass,closer_left (by linarith : x < p),
      closer_left (by linarith : x < s)]
    split_ifs with h₁ h₂
    · exact Or.inl rfl
    · linarith
    · exact Or.inr ⟨⟨by linarith,by linarith⟩,by linarith [neg_le_abs (z-s)],
        by linarith [le_abs_self (z-x)],rfl,rfl⟩
    · exact Or.inl rfl
  · simp only [fixed_right hpq (show q < x by linarith),pass,closer_right (by linarith : q < x),
      closer_right (by linarith : s < x)]
    split_ifs with h₁ h₂
    · exact Or.inl rfl
    · linarith
    · exact Or.inr ⟨⟨by linarith,by linarith⟩,by linarith [le_abs_self (z-s)],
        by linarith [neg_le_abs (z-x)],rfl,rfl⟩
    · exact Or.inl rfl


lemma pass_int (x p : ℝ) (hf : Integrable f) : Integrable (pass x p f) := by
  have hm : MeasurableSet {z : ℝ | |z-x| < |z-p|} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  exact hf.indicator hm

def allowance (x p q h d : ℝ) : ℝ → ℝ :=
  (window x p q).indicator (fun _ => 112*h^2/d^4)

lemma allowance_int (x p q h d : ℝ) : Integrable (allowance x p q h d) :=
  (integrableOn_const (μ := volume) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc

lemma allowance_sum (x h d : ℝ) (hpq : p < q) :
    (∫ z, allowance x p q h d z) = 56*(q-p)*h^2/d^4 := by
  rw [allowance,window,integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,
    Real.volume_real_Icc,max_eq_left (by linarith)]
  ring

lemma change_bound (hpq : p < q) (hd : 0 < d) (hx : x + d ≤ p ∨ q + d ≤ x)
    (hs : s ∈ Icc p q) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 7*h^2 / (z-x)^2) (z : ℝ) :
    |fixed x p q f z / (z-s)^2 - pass x s f z / (z-s)^2| ≤ allowance x p q h d z := by
  rcases fixed_change (f := f) (z := z) hpq hd hx hs with he|⟨hz,h₁,h₂,he,hf'⟩
  · rw [he,sub_self,abs_zero]
    exact indicator_nonneg (fun _ _ => by positivity) z
  rw [he,hf',zero_div,zero_sub,abs_neg,abs_of_nonneg (div_nonneg (hf z).1 (sq_nonneg _)),
    allowance,indicator_of_mem hz]
  have lo (u : ℝ) (hu : d/2 ≤ |u|) : (d/2)^2 ≤ u^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (half_pos hd).le hu 2
  calc
    _ ≤ 7*h^2/(d/2)^2/(d/2)^2 := by
      exact div_le_div₀ (by positivity)
        ((hf z).2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (lo _ h₂)))
        (by positivity) (lo _ h₁)
    _ = _ := by field_simp;ring

lemma far_site (hA : Sound A) (ha : away A p q d) (i : Fin k) :
    A.x i + d ≤ p ∨ q + d ≤ A.x i := by
  rcases ha with h|h
  · exact Or.inr (h.trans (hA.lo i))
  · exact Or.inl (by linarith [hA.hi i])

def frozen (A : Row k) (a p q : ℝ) := near p q (A.passes a p) (A.passes a q)

lemma frozen_eq (A : Row k) (a p q z : ℝ) :
    frozen A a p q z = ∑ i, fixed (A.x i) p q (A.expn a i) z := by
  unfold frozen fixed near
  split <;> rfl

lemma frozen_int (hc : Crossing a μ) (hA : Sound A) (hpq : p < q)
    (hd : A.h ≤ d) (ha : away A p q d) : Integrable (frozen A a p q) := by
  rw [show frozen A a p q = _ from funext (frozen_eq A a p q)]
  refine integrable_finset_sum _ fun i _ => ?_
  have hh := hA.hp
  rcases far_site hA ha i with hx|hx
  · rw [fixed_left hpq (by linarith : A.x i < p)]
    exact pass_int _ _ (expn_int hc hA _)
  · rw [fixed_right hpq (by linarith : q < A.x i)]
    exact pass_int _ _ (expn_int hc hA _)

lemma frozen_support (a : ℝ) (hA : Sound A) (hpq : p < q) (hd : A.h ≤ d)
    (ha : away A p q d) (hs : s ∈ Icc p q) : supported d s (frozen A a p q) := by
  intro z hz
  by_contra! h
  apply hz
  rw [frozen_eq]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_contra hi
  exact h.not_ge (fixed_support hpq (hA.hp.trans_le hd) (far_site hA ha i) hs z hi)

lemma frozen_error (hc : Crossing a μ) (hA : Sound A) (hpq : p < q)
    (hd : A.h ≤ d) (ha : away A p q d) (hs : s ∈ Icc p q) (hi : Paid s (A.passes a s)) :
    |price s (frozen A a p q) - price s (A.passes a s)| ≤ 2408*(q-p)*A.h^2/d^4 := by
  have h₀ := hA.hp.trans_le hd
  have hf := (cauchy_deriv h₀ (frozen_int hc hA hpq hd ha)
    (frozen_support a hA hpq hd ha hs)).1
  let g := fun i z => allowance (A.x i) p q A.h d z
  have hg (i : Fin k) (_ : i ∈ Finset.univ) : Integrable (g i) := allowance_int _ _ _ _ _
  unfold Paid at hf hi
  rw [price,price,← integral_sub hf hi]
  refine le_trans abs_integral_le_integral_abs ?_
  calc
    _ ≤ ∫ z, ∑ i, g i z := by
      refine integral_mono (hf.sub hi).abs (integrable_finset_sum _ hg) fun z => ?_
      rw [frozen_eq,Row.passes,Finset.sum_div,Finset.sum_div,← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        change_bound hpq h₀ (far_site hA ha i) hs (expn_bound hc hA i) z)
    _ = (k:ℝ)*(56*(q-p)*A.h^2/d^4) := by
      rw [integral_finset_sum Finset.univ hg]
      simp only [g,allowance_sum _ _ _ hpq,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
    _ ≤ _ := by
      have hk : (k:ℝ) ≤ 43 := by exact_mod_cast (show k ≤ 43 by have := hA.active;omega)
      have hqp := sub_pos.mpr hpq
      calc
        _ ≤ 43*(56*(q-p)*A.h^2/d^4) := mul_le_mul_of_nonneg_right hk (by positivity)
        _ = _ := by ring

end WeightedHilbert.Bearing.Mixed
