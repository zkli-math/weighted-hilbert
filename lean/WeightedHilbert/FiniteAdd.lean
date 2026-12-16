import WeightedHilbert.FiniteSplit
import WeightedHilbert.Phase

/-!
# Strict improvement on appending one site

At a phase maximum the Cauchy sum cannot vanish at any new real
site. Adding a small multiple of it has positive first variation,
while the change in the weight is only quadratic.
-/
noncomputable section
open Finset ComplexConjugate
open scoped Classical
namespace WeightedHilbert.FixedSize
open Rate
variable {n m : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {δ : ℝ}

def more (u : Fin n → ℂ) (z : ℂ) : Fin n ⊕ Fin 1 → ℂ := Sum.elim u (fun _ => z)

lemma new_weight (b : Fin n → ℝ) (u : Fin n → ℂ) (z : ℂ) :
    W (Sum.elim b (fun _ : Fin 1 => (1:ℝ))) (more u z) = W b u + Complex.normSq z := by
  simp [W,weight,mass,more,Fintype.sum_sum_type]

lemma new_form (x : Fin n → ℝ) (u : Fin n → ℂ) (L : ℝ) (z : ℂ) :
    H (pad x 1 L) (more u z) = H x u + 2 * (conj z * cauchy x u 0 L).re := by
  let g := fun j => Complex.I * conj z * u j / ((L-x j:ℝ):ℂ)
  have h (i) : Complex.I * conj (u i) * z / ((x i-L:ℝ):ℂ) = conj (g i) := by
    rw [show x i-L = -(L-x i) by ring,Complex.ofReal_neg]
    simp only [g,map_div₀,map_mul,Complex.conj_I,starRingEnd_self_apply,Complex.conj_ofReal]
    rw [div_neg_eq_neg_div,← neg_div]
    ring
  have hs : (∑ i, g i) = conj z * cauchy x u 0 L := by
    simp only [g,Complex.ofReal_sub,cauchy,Complex.ofReal_zero,zero_add,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have he : cForm (pad x 1 L) (more u z) =
      cForm x u + conj (∑ j, g j) + ∑ j, g j := by
    simp only [cForm, Fintype.sum_sum_type, Fintype.sum_unique, more, pad,
      Sum.elim_inl,Sum.elim_inr,Fin.val_eq_zero, Nat.cast_zero, add_zero,sub_self,
      Complex.ofReal_zero,div_zero, Finset.sum_add_distrib, map_sum]
    simp only [h]
    exact add_right_comm _ (∑ j, g j) _
  rw [H,he,hs,H,Complex.add_re,Complex.add_re,Complex.conj_re]
  ring

lemma positive_field (hb : Admissible x b) (hu : u ≠ 0) (hm : IsPhaseMax x 0 u)
    {L : ℝ} (hL : ∀ i, x i + b i + 1 ≤ L) : 0 < Complex.normSq (cauchy x u 0 L) := by
  have h (i) : 0 < L-x i := by linarith [hL i,hb.pos i]
  rw [Phase.boundary hb.injective hm (fun i => (sub_pos.mp (h i)).ne'),
    zero_pow (by decide : 2 ≠ 0),zero_add]
  obtain ⟨i,hi⟩ := exists_mass_pos hu
  exact lt_of_lt_of_le (div_pos hi (pow_pos (h i) _)) (single_le_sum
    (f := fun j => pole x (mass u) j L)
    (fun j _ => div_nonneg (mass_nonneg u j) (sq_nonneg _)) (mem_univ i))

lemma small_add {C : ℝ} (hc : 0 ≤ C) {z : ℂ} (hz : 0 < Complex.normSq z) :
    ∃ w : ℂ, C * Complex.normSq w < 2 * (conj w * z).re := by
  let q := 1+C
  have hq : 0 < q := by unfold q; positivity
  refine ⟨z / (q:ℂ),?_⟩
  rw [map_div₀ (starRingEnd ℂ),Complex.conj_ofReal,div_mul_eq_mul_div,← Complex.normSq_eq_conj_mul_self,
    ← Complex.ofReal_div,Complex.ofReal_re,Complex.normSq_eq_norm_sq,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hq,div_pow,← Complex.normSq_eq_norm_sq]
  field_simp
  unfold q
  linarith only [hz,mul_nonneg hc hz.le,hc]

lemma increase (hb : Admissible x b) (hu : u ≠ 0) (hn : 1 ≤ n)
    (he : finiteConstant n * W b u ≤ ‖hilbertSum x u‖) :
    finiteConstant n < finiteConstant (n+1) := by
  obtain ⟨v,hv,hm⟩ := phaseMaximum x (mass u) (mass_nonneg u) 0
  have hw : W b v = W b u := by rw [W,hv,W]
  have hp := W_pos hb hu
  have hv' : v ≠ 0 := by
    rintro rfl
    simp [W,weight,mass] at hw
    exact hp.ne hw
  have hh := (phaseIdentity x hb.injective v 0 le_rfl).2 hm
  simp only [phase, zero_pow (by decide : 2 ≠ 0), mul_zero,zero_mul,add_zero,hv] at hh
  have hin : finiteConstant n * W b v ≤ H x v := by
    rw [norm_hilbertSum] at he
    rw [hw]
    exact he.trans ((abs_H_le_energy phaseIdentity phaseMaximum hb.injective u).trans_eq hh)
  obtain ⟨L,hL⟩ := (Set.finite_range (fun i => x i+b i+1)).bddAbove
  have hL' (i) : x i+b i+1 ≤ L := hL (Set.mem_range_self _)
  obtain ⟨z,hz⟩ := small_add (nonneg hn) (positive_field hb hv' hm hL')
  have had := pad_adm hb 1 hL'
  have ht := small_bound had (more v z) (show 1 ≤ n+1 by omega) (by simp)
  rw [norm_hilbertSum,new_form,new_weight] at ht
  have hc := (le_abs_self _).trans ht
  have hx : 0 < W b v + Complex.normSq z :=
    add_pos_of_pos_of_nonneg (hw.symm ▸ hp) (Complex.normSq_nonneg _)
  apply (mul_lt_mul_iff_left₀ hx).mp
  linarith only [hin,hz,hc]

end WeightedHilbert.FixedSize
