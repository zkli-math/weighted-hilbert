import WeightedHilbert.Allowance

/-!
# Initial inequality for the allowances

Put the family itself in increasing order and replace every radius
by the true nearest distance. This is one of the admissible placements
in the definition of an allowance.
-/
noncomputable section
open Finset
namespace WeightedHilbert.Extension
open Insertion

def menu (L : Fee) : Allowances where
  permits X C := Cap L X C
  insert pack hy hc hd := hc.pack hd pack hy

variable {I : Type} [Fintype I] {t C : ℝ} {L : Fee}

theorem Sound.ordered (hl : Sound t L) {X : Family I} (hc : Cap L X C)
    {u : I → ℂ} (hm : mass u = X.m) : |H X.x u| ≤ C := by
  classical
  by_cases hn : 2 ≤ Fintype.card I
  · obtain ⟨e,he⟩ := Compression.exists_increasing X.adm.injective
    let b := spacing hn (X.x ∘ e)
    have hb : Nearest (X.x ∘ e) b := nearest_spacing hn he.injective
    have hsize (i : I) : 1 * X.b i ≤ b (e.symm i) := by
      obtain ⟨j,hj,h⟩ := hb.attains (e.symm i)
      rw [one_mul,← h,Function.comp_apply,e.apply_symm_apply]
      exact X.adm.sep i (e j) (fun h' => hj (by rw [h',e.symm_apply_apply]))
    have hpay := hc.pay he hb e.symm 0 1 one_pos (by simp) hsize
    rw [← e.sum_comp (fun i => L _ (X.x ∘ e) b (e.symm i) * (1*X.m i/b (e.symm i)))] at hpay
    rw [← norm_hilbertSum,← hilbertSum_comp e,norm_hilbertSum]
    refine (hl.bound hn he hb (u ∘ e)).trans ?_
    simp only [one_mul,Equiv.symm_apply_apply,← hm] at hpay
    exact hpay
  · haveI : Subsingleton I :=
      Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hz : hilbertSum X.x u = 0 := by
      apply sum_eq_zero
      intro i _
      apply sum_eq_zero
      intro j _
      rw [Subsingleton.elim i j,sub_self,Complex.ofReal_zero,div_zero]
    rw [← norm_hilbertSum,hz,norm_zero]
    exact hc.nonneg

theorem Sound.valid (hl : Sound t L) : Valid 0 (menu L) := by
  intro I _ X C hC
  obtain ⟨u,hu,hm⟩ := phaseMaximum X.x X.m X.nn 0
  have he := (phaseIdentity X.x X.adm.injective u 0 le_rfl).2 hm
  simp only [phase, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero] at he
  rw [← hu,he,zero_mul,add_zero]
  exact (le_abs_self _).trans (hl.ordered hC hu)

/-- A unit-background bound at a single common parameter. -/
def Ready (L : Fee) (s : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (X : Family I) {C : ℝ}, Cap L X C →
    energy X.x X.m 1 + s * exterior X.x X.b X.m - C ≤ s * spanLength X.x X.b

theorem Sound.exists_ready (hl : Sound t L) (ht : TestPoint t) :
    ∃ s, 0 ≤ s ∧ Ready L s :=
  transfer_allowances phaseIdentity phaseMaximum hl.valid ⟨_,hl.full ht unitSite⟩

theorem Ready.ordinary {s : ℝ} (hs : Ready L s) (hl : Sound t L) (ht : TestPoint t) :
    UnitEstimate s (envelope t) := by
  intro I _ x b m hb hm
  let X : Family I := ⟨x,b,m,hb,hm⟩
  exact hs X (hl.full ht X)

end WeightedHilbert.Extension
