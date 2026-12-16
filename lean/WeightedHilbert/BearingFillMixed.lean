import WeightedHilbert.BearingFillTwist

/-!
# Summation of the mixed costs

All terms in the nearer-site convention use the same cutoff for a fixed
pair of neighboring sites, so the mixed cost is additive in the bills.
The linear errors are controlled by the charge and the quadratic cutoff
errors leave one symmetric sum.
-/
noncomputable section
namespace WeightedHilbert.Bearing.Fill
open Profile Finset MeasureTheory
open scoped Classical

variable {a μ K : ℝ} {k l n : ℕ} {A : Row k} {B : Row l}
    {b x : Fin n → ℝ} {s : Finset (Block b)} {T : Block b}

lemma mixed_add_sum {ι : Type} (S : Finset ι) {p q : ℝ} {f g : ℝ → ℝ}
    (u v : ι → ℝ → ℝ) (hf : Integrable (weighted p q f g))
    (hu : ∀ i ∈ S, Integrable (weighted p q (u i) (v i))) :
    Integrable (weighted p q (fun z => f z + ∑ i ∈ S, u i z) (fun z => g z + ∑ i ∈ S, v i z)) ∧
    angle p q (fun z => f z + ∑ i ∈ S, u i z) (fun z => g z + ∑ i ∈ S, v i z) =
      angle p q f g + ∑ i ∈ S, angle p q (u i) (v i) := by
  have he : weighted p q (fun z => f z + ∑ i ∈ S, u i z) (fun z => g z + ∑ i ∈ S, v i z) =
      fun z => weighted p q f g z + ∑ i ∈ S, weighted p q (u i) (v i) z := by
    funext z
    by_cases h : z < (p+q)/2 <;> simp [weighted,near,h,mul_add,Finset.mul_sum]
  have hs := integrable_finset_sum S hu
  unfold angle
  rw [he]
  exact ⟨hf.add hs, by rw [integral_add hf hs,integral_finset_sum S hu]⟩

lemma mixed_other (hmx : MixedPrices a K) (hA : Sound A) (hB : Sound B) (h : apart A B)
    (i j : Fin l) (hij : i.val+1 = j.val) :
    Integrable (weighted (B.x i) (B.x j) (A.passes a (B.x i)) (A.passes a (B.x j))) ∧
    |angle (B.x i) (B.x j) (A.passes a (B.x i)) (A.passes a (B.x j)) -
      (if 2*A.h ≤ dist A B then D a * A.rotate (B.x i) (B.x j) else 0)| ≤
      K * (2 * tax A B + 4 * mixedTerm A B) := by
  have hpq := hB.hp.trans_le (hB.sep i j (show i.val < j.val by omega))
  obtain ⟨hi,he⟩ := hmx.other hA (sub_pos.mp hpq) (dist_left hB h) (away_dist hA hB h i j)
  refine ⟨hi,he.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hmx.one))⟩
  apply add_le_add
  · have he' : 0 ≤ expense A (dist A B) := by
      have := hA.hp
      have := hA.nn
      unfold expense
      positivity
    rw [tax_eq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hB.step i j hij) he'
  · apply le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpq.le (hB.step i j hij) 2)
        (sq_nonneg A.h)) (by positivity : 0 ≤ (dist A B)^4))
    unfold mixedTerm
    exact le_of_eq (by ring)

lemma rotation_mul (x : Fin n → ℝ) (s : Finset (Block b)) (T : Block b) (a p q : ℝ) :
    (∑ A ∈ s.erase T, if 2*(row x A).h ≤ dist (row x A) (row x T)
      then D a * (row x A).rotate p q else 0) = D a * rotation x s T p q := by
  rw [rotation,Finset.mul_sum]
  refine sum_congr rfl fun A _ => ?_
  split_ifs <;> simp

lemma mixed_price (hmx : MixedPrices a K) (h : Layout x b s) (ht : T ∈ s)
    (i j : Fin T.len) (hij : i.val+1 = j.val) :
    Integrable (weighted ((row x T).x i) ((row x T).x j)
      (bill x s T a i) (bill x s T a j)) ∧
    |angle ((row x T).x i) ((row x T).x j) (bill x s T a i) (bill x s T a j) -
      (reference a i j + D a * rotation x s T ((row x T).x i) ((row x T).x j))| ≤
      2 * K * chargeB x s T +
        4 * K * ∑ A ∈ s.erase T, mixedTerm (row x A) (row x T) := by
  have hB := h.regular T ht
  obtain ⟨ho,he⟩ := hmx.own hB i j hij
  have hpass (A) (ha : A ∈ s.erase T) := mixed_other hmx
    (h.regular A (mem_erase.mp ha).2) hB
    (h.disjoint A (mem_erase.mp ha).2 T ht (mem_erase.mp ha).1) i j hij
  obtain ⟨hi,heq⟩ := mixed_add_sum (s.erase T)
    (fun A => (row x A).passes a ((row x T).x i))
    (fun A => (row x A).passes a ((row x T).x j)) ho (fun A ha => (hpass A ha).1)
  refine ⟨hi,?_⟩
  have hsum := sum_le_sum fun A ha => (hpass A ha).2
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hsum
  have hs := (Finset.abs_sum_le_sum_abs _ _).trans hsum
  rw [sum_sub_distrib,rotation_mul] at hs
  have heq' : angle ((row x T).x i) ((row x T).x j) (bill x s T a i) (bill x s T a j) = _ := heq
  rw [heq',charge_eq]
  apply abs_le.mpr
  have hn := mul_nonneg (zero_le_one.trans hmx.one) hB.nn
  constructor <;> linarith only [abs_le.mp hs,abs_le.mp he,hn]

theorem mixed_total (hc : Crossing a μ) (hmx : MixedPrices a K) (h : Layout x b s)
    (ht : T ∈ s) (i j : Fin T.len) (hij : i.val+1 = j.val) :
    Integrable (weighted (x (T.site i)) (x (T.site j)) (bill x s T a i) (bill x s T a j)) ∧
    |angle (x (T.site i)) (x (T.site j)) (bill x s T a i) (bill x s T a j) -
        (reference a i j + 2*Real.pi*(shift a i - shift a j))| ≤
      (2*K + 600000*D a + 4) * (chargeB x s T + ∑ r, hole x s T a r) +
        4 * K * ∑ A ∈ s.erase T, mixedTerm (row x A) (row x T) := by
  obtain ⟨hi,hu⟩ := mixed_price hmx h ht i j hij
  refine ⟨hi,?_⟩
  have hs := rotation_shift hc h ht i j hij
  have hn := hole_nn hc h ht
  have hg := sum_nonneg (s := Finset.univ) fun r _ => hn r
  have hl := single_le_sum (f := hole x s T a) (fun r _ => hn r) (mem_univ i)
  have hr := single_le_sum (f := hole x s T a) (fun r _ => hn r) (mem_univ j)
  have hd := mul_le_mul_of_nonneg_left (err_le h ht) (D_pos hc).le
  have h₁ := mul_nonneg (zero_le_one.trans hmx.one) hg
  have h₂ := mul_nonneg (D_pos hc).le hg
  change |angle ((row x T).x i) ((row x T).x j) (bill x s T a i) (bill x s T a j) - _| ≤ _
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hu, abs_le.mp hs, hl,hr,hd,h₁,h₂,charge_nn h ht]

end WeightedHilbert.Bearing.Fill
