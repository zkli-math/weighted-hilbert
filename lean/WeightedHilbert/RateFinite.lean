import WeightedHilbert.Statement
import WeightedHilbert.KernelBounds
import WeightedHilbert.RateBase

/-!
# The least constant for exactly N points

Add zero coefficients at distant locations and sort the resulting
configuration. This allows us to use the insertion result with
arbitrary admissible radii and with an upper bound for the size.
-/
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace WeightedHilbert.Rate
open Insertion
variable {n N : ℕ} {ι : Type} [Fintype ι] {x b : ι → ℝ} {u : ι → ℂ} {a μ : ℝ}

def ratiosOf (n : ℕ) : Set ℝ :=
  {r | ∃ (x b : Fin n → ℝ) (u : Fin n → ℂ),
    StrictMono x ∧ Nearest x b ∧ u ≠ 0 ∧ ‖hilbertSum x u‖ / W b u = r}

def finiteConstant (n : ℕ) := sSup (ratiosOf n)

lemma bounded_ratios (n : ℕ) : BddAbove (ratiosOf n) := by
  refine ⟨3.19,?_⟩
  rintro _ ⟨x,b,u,_,hb,hu,rfl⟩
  rw [norm_hilbertSum]
  exact (div_le_iff₀ (W_pos hb.toAdmissible hu)).mpr (upper_319 x b hb u)

lemma ratio_at_card (hb : Admissible x b) (hw : 0 < W b u) (hn : 2 ≤ Fintype.card ι) :
    ∃ r ∈ ratiosOf (Fintype.card ι), ‖hilbertSum x u‖ / W b u ≤ r := by
  letI := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨d,hd,hle⟩ := admissible_exists_nearest hb
  obtain ⟨e,he⟩ := Compression.exists_increasing hb.injective
  have hu : u ≠ 0 := by
    intro hu
    rw [hu] at hw
    simp [W,weight,mass] at hw
  have hu' : u ∘ e ≠ 0 := by
    intro h
    apply hu
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun h j
  have heq : W (d ∘ e) (u ∘ e) = W d u := Compression.weight_comp e d (mass u)
  refine ⟨_,⟨x ∘ e,d ∘ e,u ∘ e,he,Compression.nearest_comp e hd,hu',rfl⟩,?_⟩
  rw [hilbertSum_comp,heq]
  refine div_le_div_of_nonneg_left (norm_nonneg _) (W_pos hd.toAdmissible hu) ?_
  unfold W weight
  exact sum_le_sum fun i _ => div_le_div_of_nonneg_left (mass_nonneg u i) (hb.pos i) (hle i)

def pad (x : ι → ℝ) (n : ℕ) (L : ℝ) : (ι ⊕ Fin n) → ℝ :=
  Sum.elim x (fun i => L + (i.val:ℝ))

lemma extra_sep {i j : Fin n} (L : ℝ) (h : i ≠ j) :
    1 ≤ |L + (i.val:ℝ) - (L + (j.val:ℝ))| := by
  rw [add_sub_add_left_eq_sub]
  rcases lt_or_gt_of_ne h with h|h
  · rw [abs_sub_comm]
    exact le_trans (by have : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
                       linarith) (le_abs_self _)
  · exact le_trans (by have : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val by omega)
                       linarith) (le_abs_self _)

omit [Fintype ι] in
lemma pad_adm (hb : Admissible x b) (n : ℕ) {L : ℝ}
    (h : ∀ i, x i + b i + 1 ≤ L) :
    Admissible (pad x n L) (Sum.elim b (fun _ => 1)) := by
  constructor
  · rintro (i|i)
    · exact hb.pos i
    · exact one_pos
  rintro (i|i) (j|j) hij
  · exact hb.sep i j (fun he => hij (congrArg Sum.inl he))
  · change b i ≤ |x i - (L + (j.val:ℝ))|
    rw [abs_sub_comm]
    exact le_trans (by linarith only [h i, Nat.cast_nonneg (α := ℝ) j.val]) (le_abs_self _)
  · change 1 ≤ |L + (i.val:ℝ) - x j|
    exact le_trans (by linarith only [h j, hb.pos j,Nat.cast_nonneg (α := ℝ) i.val])
      (le_abs_self _)
  · exact extra_sep L (fun he => hij (congrArg Sum.inr he))

lemma padded (hb : Admissible x b) (hw : 0 < W b u)
    (hN : 2 ≤ N) (hn : Fintype.card ι ≤ N) :
    ∃ r ∈ ratiosOf N, ‖hilbertSum x u‖ / W b u ≤ r := by
  obtain ⟨L,hL⟩ := (Set.finite_range (fun i => x i+b i+1)).bddAbove
  let k := N - Fintype.card ι
  let v : ι ⊕ Fin k → ℂ := Sum.elim u (fun _ => 0)
  let d : ι ⊕ Fin k → ℝ := Sum.elim b (fun _ => 1)
  have hb' : Admissible (pad x k L) d := pad_adm hb k (fun i => hL (Set.mem_range_self i))
  have heq : Fintype.card (ι ⊕ Fin k) = N := by
    rw [Fintype.card_sum,Fintype.card_fin]; unfold k; omega
  have hw' : W d v = W b u := by simp [W,weight,d,v,mass,Fintype.sum_sum_type]
  have hh : hilbertSum (pad x k L) v = hilbertSum x u := by
    simp [hilbertSum,pad,v,Fintype.sum_sum_type]
  have h := ratio_at_card hb' (u := v) (hw'.symm ▸ hw) (by omega)
  rw [heq,hw',hh] at h
  exact h

lemma nonempty_ratios (hN : 2 ≤ N) : (ratiosOf N).Nonempty := by
  let u : Unit → ℂ := fun _ => 1
  have hw : 0 < W start.family.b u := by simp [W,start,weight,mass,u]
  obtain ⟨r,hr,_⟩ := padded start.family.adm hw hN (by simpa [start] using (show 1 ≤ N by omega))
  exact ⟨r,hr⟩

lemma finite_nonneg (hN : 2 ≤ N) : 0 ≤ finiteConstant N := by
  obtain ⟨r,hr⟩ := nonempty_ratios hN
  refine le_trans ?_ (le_csSup (bounded_ratios N) hr)
  obtain ⟨x,b,u,_,hb,hu,rfl⟩ := hr
  exact div_nonneg (norm_nonneg _) (W_pos hb.toAdmissible hu).le

lemma finite_mono (hn : 2 ≤ n) (h : n ≤ N) : finiteConstant n ≤ finiteConstant N := by
  refine csSup_le (nonempty_ratios hn) ?_
  rintro _ ⟨x,b,u,_,hb,hu,rfl⟩
  obtain ⟨r,hr,hl⟩ := padded hb.toAdmissible (W_pos hb.toAdmissible hu)
    (hn.trans h) (by simpa using h)
  exact hl.trans (le_csSup (bounded_ratios N) hr)

theorem finite_of_state (hN : 2 ≤ N) (X : State) (hw : 0 < wt X) (hn : size X ≤ N) :
    energy X.family.x X.family.m 0 / wt X ≤ finiteConstant N := by
  obtain ⟨v,hv,hm⟩ := phaseMaximum X.family.x X.family.m X.family.nn 0
  have he := (phaseIdentity X.family.x X.family.adm.injective v 0 le_rfl).2 hm
  simp only [phase,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero] at he
  have hw' : W X.family.b v = wt X := by rw [W,hv,wt]
  unfold size at hn
  obtain ⟨r,hr,hl⟩ := padded X.family.adm (u := v) (by rwa [hw']) hN (by exact_mod_cast hn)
  rw [norm_hilbertSum,hw'] at hl
  refine le_trans ?_ (hl.trans (le_csSup (bounded_ratios N) hr))
  rw [← hv,he]
  exact div_le_div_of_nonneg_right (le_abs_self _) hw.le

end WeightedHilbert.Rate
