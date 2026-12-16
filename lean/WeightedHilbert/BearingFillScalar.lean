import WeightedHilbert.BearingFillCauchy

/-!
# The scalar cost of the whole bill

The nonnegative hole is the scalar remainder multiplied by D and
the minimum spacing of the observing row. A row omitted from the ideal
cover is charged using its coarse bound and the inequality d < 2h.
-/
noncomputable section
namespace WeightedHilbert.Bearing.Fill
open Profile Finset MeasureTheory
open scoped Classical

variable {a μ C : ℝ} {k l n : ℕ} {A : Row k} {B : Row l}
    {b x : Fin n → ℝ} {s : Finset (Block b)} {T : Block b}

lemma D_pos (hc : Crossing a μ) : 0 < D a :=
  mul_pos (by positivity) hc.pos

def hole (x : Fin n → ℝ) (s : Finset (Block b)) (T : Block b) (a : ℝ) (i : Fin T.len) :=
  D a * (row x T).h * uncovered x s T (reciprocal ((row x T).x i))

lemma hole_nn (hc : Crossing a μ) (h : Layout x b s) (ht : T ∈ s) (i : Fin T.len) :
    0 ≤ hole x s T a i := by
  have hB := h.regular T ht
  have hp := site_interior hB i
  exact mul_nonneg (mul_pos (D_pos hc) hB.hp).le
    (uncovered_nn h ht (reciprocal_potential hp.1 hp.2))

lemma scalar_remainder (x : Fin n → ℝ) (s : Finset (Block b)) (T : Block b) (p : ℝ) :
    uncovered x s T (reciprocal p) = (row x T).inside p -
      ∑ A ∈ s.erase T, if 2*(row x A).h ≤ dist (row x A) (row x T)
        then (row x A).outside p else 0 := by
  unfold uncovered distant
  simp_rw [reciprocal_inside, reciprocal_outside, Finset.sum_filter]

lemma paid_add_sum {ι : Type} (S : Finset ι) {p : ℝ} {f : ℝ → ℝ} (g : ι → ℝ → ℝ)
    (hf : Paid p f) (hg : ∀ i ∈ S, Paid p (g i)) :
    Paid p (fun z => f z + ∑ i ∈ S, g i z) ∧
    price p (fun z => f z + ∑ i ∈ S, g i z) = price p f + ∑ i ∈ S, price p (g i) := by
  have he : (fun z => (f z + ∑ i ∈ S, g i z)/(z-p)^2) =
      fun z => f z/(z-p)^2 + ∑ i ∈ S, g i z/(z-p)^2 := by
    funext z
    rw [add_div,sum_div]
  unfold Paid at hf hg ⊢
  have hs := integrable_finset_sum S hg
  unfold price
  rw [he]
  exact ⟨hf.add hs, by rw [integral_add hf hs, integral_finset_sum S hg]⟩

lemma short_estimate (hA : Sound A) (hB : Sound B) (h : apart A B)
    (hs : ¬2*A.h ≤ dist A B) :
    B.h * (A.h / (dist A B)^2) ≤ 4 * tax A B := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (direct_le hA hB) (by norm_num : (0:ℝ) ≤ 4))
  have hd := dist_pos hA hB h
  have ha := hA.hp
  have hb := hB.hp
  have he := pow_le_pow_left₀ hd.le (not_le.mp hs).le 2
  unfold direct
  field_simp
  linarith only [he]

lemma scalar_other (hsc : ScalarPrices a μ C) (hA : Sound A) (hB : Sound B)
    (h : apart A B) (i : Fin l) :
    Paid (B.x i) (A.passes a (B.x i)) ∧
    B.h * price (B.x i) (A.passes a (B.x i)) ≤
      D a * B.h * (if 2*A.h ≤ dist A B then A.outside (B.x i) else 0) +
        4*C * tax A B := by
  obtain ⟨hp,hu,he⟩ := hsc.other hA (dist_left hB h) (away_dist hA hB h i i)
  have hC := zero_le_one.trans hsc.one
  refine ⟨hp,?_⟩
  split_ifs with hfar
  · have hv := mul_le_mul_of_nonneg_left (abs_le.mp (he hfar)).2 hB.hp.le
    have hnn := mul_nonneg hC (tax_nn hA hB)
    rw [tax_eq] at hnn ⊢
    linarith only [hv,hnn]
  · have hv := mul_le_mul_of_nonneg_left hu hB.hp.le
    rw [mul_div_assoc] at hv
    linarith only [hv,mul_le_mul_of_nonneg_left (short_estimate hA hB h hfar) hC]

theorem nominal_price (hsc : ScalarPrices a μ C) (h : Layout x b s)
    (ht : T ∈ s) (i : Fin T.len) :
    Paid ((row x T).x i) (bill x s T a i) ∧
    (row x T).h * price ((row x T).x i) (bill x s T a i) + hole x s T a i ≤
      2*Real.pi*μ + 4*C*chargeB x s T := by
  have hB := h.regular T ht
  obtain ⟨ho,ho'⟩ := hsc.own hB i
  have he (A) (ha : A ∈ s.erase T) := scalar_other hsc
    (h.regular A (mem_erase.mp ha).2) hB
    (h.disjoint A (mem_erase.mp ha).2 T ht (mem_erase.mp ha).1) i
  obtain ⟨hi,hp⟩ := paid_add_sum (s.erase T)
    (fun A => (row x A).passes a ((row x T).x i)) ho (fun A ha => (he A ha).1)
  refine ⟨hi,?_⟩
  have hsum := sum_le_sum fun A ha => (he A ha).2
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hsum
  have hob := mul_le_mul_of_nonneg_left (abs_le.mp ho').2 hB.hp.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hB.hp.ne',mul_div_cancel₀ _ hB.hp.ne'] at hob
  have hp' : price ((row x T).x i) (bill x s T a i) = _ := hp
  rw [hp',hole,scalar_remainder,charge_eq]
  have hnn := mul_nonneg (zero_le_one.trans hsc.one) hB.nn
  linarith only [hsum,hob,hnn]

lemma rescale {H r e P g L u : ℝ} (hH : 0 < H) (hr : H ≤ r)
    (hr' : r ≤ H*(1+1000*e)) (he : e ≤ 1/10^6) (heu : e ≤ u)
    (hg : 0 ≤ g) (hC : 0 ≤ C) (hu : 0 ≤ u) (hp : H*P + g ≤ L + 4*C*u) :
    r*P + g ≤ L + (1000*|L|+8*C)*u := by
  let t := r/H
  have ht : 1 ≤ t := (one_le_div hH).mpr hr
  have ht' : t ≤ 1+1000*e := (div_le_iff₀ hH).mpr (by linarith)
  have ht₂ : t ≤ 2 := by linarith only [ht',he]
  have ht₃ : t-1 ≤ 1000*u := by linarith only [ht',heu]
  have hu' := mul_le_mul (le_abs_self L) ht₃ (sub_nonneg.mpr ht) (abs_nonneg _)
  have htp := mul_le_mul_of_nonneg_left hp (zero_le_one.trans ht)
  have htr : t*H = r := div_mul_cancel₀ _ hH.ne'
  linarith only [hu',htp,mul_le_mul_of_nonneg_right ht hg,
    mul_le_mul_of_nonneg_right ht₂ (mul_nonneg hC hu),congrArg (· * P) htr]

theorem scalar (hc : Crossing a μ) (hsc : ScalarPrices a μ C) (h : Layout x b s)
    (ht : T ∈ s) (i : Fin T.len) :
    0 ≤ hole x s T a i ∧ Paid (x (T.site i)) (bill x s T a i) ∧
    b (T.site i) * price (x (T.site i)) (bill x s T a i) + hole x s T a i ≤
      2*Real.pi*μ + (1000*|2*Real.pi*μ|+8*C)*chargeB x s T := by
  obtain ⟨hi,hp⟩ := nominal_price hsc h ht i
  have hB := h.regular T ht
  obtain ⟨hl,hu⟩ := h.range T ht i
  have hn := hole_nn hc h ht i
  exact ⟨hn,hi,rescale hB.hp hl hu hB.small (err_le h ht) hn
    (zero_le_one.trans hsc.one) (charge_nn h ht) hp⟩

end WeightedHilbert.Bearing.Fill
