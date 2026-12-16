import WeightedHilbert.BearingLocal
import WeightedHilbert.BearingBandOutKernel

/-!
# Logarithmic price on a short list

The scale separation on a single representative from each active
block supplies the inversion estimate for every distinct pair. We
can therefore reindex the active sites by their own cardinality before
applying the dyadic packing bound. All other contributions use the
one-sided reciprocal-distance estimate.
-/
noncomputable section
open Finset
open scoped Classical
namespace WeightedHilbert.Bearing.Band.Local
open Strings

variable {n K : ℕ} {x b r : Fin n → ℝ} {R : ℝ}

/-- The ambient dimension of the original list does not enter the estimate. -/
private theorem list_sum {s : Finset (Fin n)} {z p : Fin n → ℝ} {N : ℕ}
    (hn : s.card ≤ N) (hN : 2 ≤ N) (hz : ∀ i ∈ s, |z i| ≤ 1)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j ≤ (z i-z j)^2) :
    ∑ i ∈ s, p i ≤ (517/Real.log 2) * Real.log N := by
  let e := s.equivFin.symm
  have he : (∑ i ∈ s, p i) = ∑ j : Fin s.card, p (e j).val := by
    rw [sum_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  rw [he]
  refine Rate.sum_separated hn hN (z := fun j => z (e j).val)
    (fun j _ => hz _ (e j).property) (fun j _ => hp _ (e j).property) ?_
  intro j _ l _ hjl
  exact h _ (e j).property _ (e l).property
    (fun heq => Rate.apart_ne hjl (e.injective (Subtype.ext heq)))

private theorem kernel_list (hx : StrictMono x) (hb : Admissible x b)
    (s : Finset (Fin n)) (i : Fin n) : (∑ j ∈ s, Rate.kernel x b j i) ≤ 4 := by
  have he (j : Fin n) : Rate.kernel x b j i = Rate.kernel x b i j := by
    rw [Rate.kernel,Rate.kernel,mul_comm,abs_sub_comm]
  simp_rw [he]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun j _ _ => Rate.kernel_nn hb i j)) ?_
  rw [← sum_erase_add _ _ (mem_univ i)]
  have hi : Rate.kernel x b i i = 0 := by simp [Rate.kernel]
  rw [hi,add_zero,← sum_filter_add_sum_filter_not _ (fun j => i < j)]
  have hr := Out.side hb i ((univ.erase i).filter (fun j => i < j))
    (fun _ h => ne_of_mem_erase (mem_filter.mp h).1)
    (Or.inl (fun j h => (hx (mem_filter.mp h).2).le))
  have hl := Out.side hb i ((univ.erase i).filter (fun j => ¬ i < j))
    (fun _ h => ne_of_mem_erase (mem_filter.mp h).1)
    (Or.inr (fun j h => hx.monotone (not_lt.mp (mem_filter.mp h).2)))
  exact (add_le_add hr hl).trans (by norm_num)

private theorem scaled_image (hx : StrictMono x) (hr : Scales x b r R)
    {i j l : Fin n} (hj : ActiveBlock b j) (hl : ActiveBlock b l)
    (hd : ¬ Out.Same b j l) (hji : j ≠ i) (hli : l ≠ i) :
    r j * Rate.kernel x b j i * (r l * Rate.kernel x b l i) ≤
      (Rate.imagePoint x b i j - Rate.imagePoint x b i l)^2 := by
  rw [Rate.image_formula hx hji hli]
  have hq := mul_le_mul_of_nonneg_right (hr.separated j l hj hl hd) (sq_nonneg (b i))
  calc
    _ = (r j * r l * (b j * b l) * (b i)^2) / (|x j-x i|^2 * |x l-x i|^2) := by
      unfold Rate.kernel
      rw [← mul_div_assoc, ← mul_div_assoc, div_mul_div_comm]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right hq (by positivity)

private theorem scaled_le_one (hb : Admissible x b) (hr : Scales x b r R)
    {i j : Fin n} (hi : ActiveBlock b i) (hj : ActiveBlock b j)
    (hd : ¬ Out.Same b j i) (hne : j ≠ i) :
    r j * Rate.kernel x b j i ≤ 1 := by
  have h₁ := hr.separated j i hj hi hd
  have hp := (hb.pos j).trans_le (hb.sep j i hne)
  have h₃ := le_mul_of_one_le_right (show 0 ≤ r j by linarith [(hr.bounds j).1])
    (hr.bounds i).1
  rw [Rate.kernel,← mul_div_assoc,div_le_one (sq_pos_of_pos hp)]
  exact (mul_le_mul_of_nonneg_right h₃ (mul_nonneg (hb.pos j).le (hb.pos i).le)).trans h₁

private theorem active_list (hK : 1 ≤ K) (hx : StrictMono x) (hb : Admissible x b)
    (hr : Scales x b r R) {s : Finset (Fin n)} (hs : Single b s) (hc : s.card ≤ 2*K)
    {i : Fin n} (hi : i ∈ s) (ha : ActiveBlock b i) :
    ∑ j ∈ s, r j * Rate.kernel x b j i ≤
      (517/Real.log 2) * Real.log (2*(K:ℝ)) + 4 := by
  rw [← sum_erase_add _ _ hi]
  have h0 : r i * Rate.kernel x b i i = 0 := by simp [Rate.kernel]
  rw [h0,add_zero,← sum_filter_add_sum_filter_not _ (ActiveBlock b)]
  apply add_le_add
  · let T := (s.erase i).filter (ActiveBlock b)
    have hsize : T.card ≤ 2*K := (card_filter_le _ _).trans (card_erase_le.trans hc)
    have hmem (j : Fin n) (hj : j ∈ T) : j ≠ i ∧ j ∈ s ∧ ActiveBlock b j := by
      obtain ⟨h,h'⟩ := mem_filter.mp hj
      exact ⟨(mem_erase.mp h).1,(mem_erase.mp h).2,h'⟩
    have he : (2:ℝ)*(K:ℝ) = ((2*K:ℕ):ℝ) := by push_cast; rfl
    rw [he]
    refine list_sum hsize (by omega) (z := Rate.imagePoint x b i)
      (fun j hj => Rate.image_bound hb (hmem j hj).1) ?_ ?_
    · intro j hj
      obtain ⟨hne,hj',ha'⟩ := hmem j hj
      exact ⟨mul_nonneg (zero_le_one.trans (hr.bounds j).1) (Rate.kernel_nn hb _ _),
        scaled_le_one hb hr ha ha' (hs j hj' i hi hne) hne⟩
    · intro j hj l hl hjl
      obtain ⟨hji,hj',haj⟩ := hmem j hj
      obtain ⟨hli,hl',hal⟩ := hmem l hl
      exact scaled_image hx hr haj hal (hs j hj' l hl' hjl) hji hli
  · refine le_trans ?_ (kernel_list hx hb ((s.erase i).filter (fun j => ¬ ActiveBlock b j)) i)
    refine sum_le_sum (fun j hj => ?_)
    rw [hr.plain j (mem_filter.mp hj).2,one_mul]

/-- In a list of at most 2K distinct active representatives, inversion
at a marked site costs only a logarithm of the window size. -/
theorem logs : Logs := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 + 521/Real.log 2,by positivity,?_⟩
  intro n K x b r R hK hx hb hr s hs hc i hi
  by_cases ha : ActiveBlock b i
  · rw [if_pos ha]
    refine (active_list hK hx hb hr hs hc hi ha).trans ?_
    have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
    have ht : Real.log 2 ≤ Real.log (2*(K:ℝ)) :=
      Real.log_le_log (by norm_num) (by linarith)
    field_simp
    nlinarith [mul_pos hl (hl.trans_le ht)]
  · rw [if_neg ha]
    have hR := zero_le_one.trans ((hr.bounds i).1.trans (hr.bounds i).2)
    calc
      _ ≤ ∑ j ∈ s, R * Rate.kernel x b j i :=
        sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hr.bounds j).2 (Rate.kernel_nn hb _ _))
      _ ≤ R * 4 := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (kernel_list hx hb s i) hR
      _ ≤ _ := by
        rw [mul_comm R]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hR

end WeightedHilbert.Bearing.Band.Local
