import WeightedHilbert.BearingLocalSharp

/-!
# A second proof of the upper bound at fixed size

This one does not need the estimate for the arguments. On every
marked block considered alone the original spacings are admissible
and the smaller allowance applies. Use the same estimate for pairs
in different blocks as in the proof about truncations.
-/
noncomputable section
open Finset ComplexConjugate
open scoped Classical
namespace WeightedHilbert.Bearing.Band.Local
open Profile Strings

variable {n K m : ℕ} {x b : Fin n → ℝ} {a μ : ℝ} {f : Tab.Data.Files}

lemma short_list (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (ha : TestPoint a) (hn : 2 ≤ n) (hs : n ≤ 43) (hx : StrictMono x)
    (hb : Admissible x b) (u : Fin n → ℂ) : |H x u| ≤ tabLevel * W b u := by
  haveI : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
  obtain ⟨d,hd,hb'⟩ := admissible_exists_nearest hb
  have no (j : Fin n) (k : ℕ) (hk : 42 ≤ k) : ¬ InteriorLength d j k := by
    rintro ⟨l,r,_,_,_,_,he,⟨p,hp,_⟩,⟨q,hq,_⟩,_⟩
    omega
  have hw (k : ℕ) (hk : 42 ≤ k) : blockWeight k d u = 0 := by
    exact sum_eq_zero fun i _ => if_neg (no i k hk)
  have he := nearby_of_checks hr ht ha (by omega) hx hd u
  rw [hw 42 le_rfl,hw 43 (by decide),mul_zero,mul_zero,zero_add,zero_add] at he
  have ho := split_weight hd.pos u
  rw [hw 42 le_rfl,hw 43 (by decide),zero_add,zero_add] at ho
  rw [← ho] at he
  exact he.trans (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun j _ =>
    div_le_div_of_nonneg_left (mass_nonneg u j) (hb.pos j) (hb' j)) (by norm_num [tabLevel]))

lemma block_sum (x : Fin n → ℝ) (u : Fin n → ℂ) (B : Block b) (hk : 42 ≤ K) :
    within x u K B = H (x ∘ B.site) (u ∘ B.site) := by
  rw [← Window.full]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have ha := B.active
  have h₁ : B.site i < B.site j ↔ i < j := by
    simp only [Fin.lt_def,Block.val,add_lt_add_iff_left]
  have h₂ : (B.site j).val ≤ (B.site i).val+K := by
    simp only [Block.val]
    omega
  simp only [term,Function.comp_apply,h₁,h₂,show j.val ≤ i.val+B.len by omega]

lemma grouped_bound (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (ha : TestPoint a) (hx : StrictMono x) (hb : Admissible x b)
    (u : Fin n → ℂ) (hk : 42 ≤ K) : |grouped x b u K| ≤ tabLevel * W b u := by
  have hw : (∑ B : Block b, weightB u B) ≤ W b u :=
    Block.sum_le hb.pos (size_nonneg hb.pos u)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hw (show 0 ≤ tabLevel by norm_num [tabLevel])))
  rw [mul_sum]
  refine sum_le_sum fun B _ => ?_
  rw [block_sum x u B hk]
  have hf : StrictMono B.site := by
    intro i j hij
    simp only [Fin.lt_def,Block.val,add_lt_add_iff_left]
    exact hij
  have hB : Admissible (x ∘ B.site) (b ∘ B.site) :=
    ⟨fun i => hb.pos _,fun i j hij => hb.sep _ _ (hf.injective.ne hij)⟩
  have ha' := B.active
  exact short_list hr ht ha (by omega) (by omega) (hx.comp hf) hB _

theorem alternate_of_checks (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (hc : Crossing a μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n K : ℕ} {x b : Fin n → ℝ},
      2 ≤ n → StrictMono x → Nearest x b → ∀ u : Fin n → ℂ, 42 ≤ K →
      H x u ≤ partialSum x u K →
      c * W b u ≤ lengthLog K ^ 4 * defect x b u μ := by
  obtain ⟨C,hC,h⟩ := cross_of_checks hr ht hc
  let d := (μ-tabLevel)/2
  have hd : 0 < d := div_pos (sub_pos.mpr hc.tab_lt) (by norm_num)
  let t := min 1 (d/C)
  have hp : 0 < t := by unfold t; positivity
  have ho : t ≤ 1 := min_le_left _ _
  have hs : C*t ≤ d := by rw [mul_comm];exact (le_div_iff₀ hC).mp (min_le_right _ _)
  refine ⟨d/(1+C/t^7),by positivity,?_⟩
  intro n K x b hn hx hb u hk he
  have he' : μ * W b u ≤ partialSum x u K + defect x b u μ := by
    unfold defect
    linarith only [he]
  have h₁ := (abs_le.mp (grouped_bound hr ht hc.test hx hb.toAdmissible u hk)).2
  have h₂ := (abs_le.mp (h (show 1 ≤ K by omega) hn hx hb u t hp ho)).2
  have h₃ := mul_le_mul_of_nonneg_right hs (W_nonneg hb.toAdmissible u)
  have h₄ := le_mul_of_one_le_left ((Polar.setup hr ht hc hn hx hb).defect_nn u)
    (one_le_pow₀ (length_le (show 1 ≤ K by omega)) (n := 4))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  unfold d at h₃ ⊢
  simp only [div_eq_mul_inv] at h₂ h₃ ⊢
  linarith only [he',h₁,h₂,h₃,h₄]

/-- Take K = n. This route uses the entry estimate but neither the
relative phase integral nor the numerical signs of the model sums. -/
theorem alternate_rate (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (hc : Crossing a μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} {x b : Fin n → ℝ}, 42 ≤ n → StrictMono x →
      Nearest x b → ∀ u : Fin n → ℂ,
      c * W b u ≤ (Real.log n)^4 * (μ * W b u - |H x u|) := by
  obtain ⟨c,hc',h⟩ := alternate_of_checks hr ht hc
  refine ⟨c/4^4,by positivity,?_⟩
  intro n x b hn hx hb u
  have hn' : 2 ≤ n := by omega
  have haux (v : Fin n → ℂ) : c * W b v ≤ (4*Real.log n)^4 * defect x b v μ :=
    (h hn' hx hb v hn (Window.full x v).ge).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (zero_le_one.trans (length_le (by omega))) (log_upper hn') 4)
        ((Polar.setup hr ht hc hn' hx hb).defect_nn v))
  have h' : c * W b u ≤ (4*Real.log n)^4 * (μ * W b u - |H x u|) := by
    rcases le_total 0 (H x u) with hp|hp
    · rw [abs_of_nonneg hp]
      exact haux u
    · rw [abs_of_nonpos hp]
      have hv := haux (fun i => conj (u i))
      rwa [defect,H_conj,W,mass_conj] at hv
  rw [mul_pow] at h'
  linarith only [h']

end WeightedHilbert.Bearing.Band.Local
