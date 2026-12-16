import WeightedHilbert.AllowanceBound

/-!
# Which allowance is available on a padded progression?

Realized spacings cannot increase in any placement. The adjacent
zero sites therefore fix the block and guarantee the allowance for
its own length, even if this is the smaller of the two active costs.
-/
noncomputable section
open Set Filter Topology
namespace WeightedHilbert.Extension
open Insertion Insertion.Endpoints Strings

variable {I : Type} {n N : ℕ} {x b : Fin N → ℝ}
  {e : I → Fin N} {z h t s δ : ℝ} {L : Fee}

lemma preserve {y c : I → ℝ} (hc : Nearest y c) (hb : Admissible x b)
    (hh : 0 < h) (he : ∀ i, x (e i) = z+h*y i) (hr : ∀ i, h*c i ≤ b (e i)) (i : I) :
    b (e i) = h*c i := by
  obtain ⟨j,hj,hd⟩ := hc.attains i
  have hen : e i ≠ e j := by
    intro h'
    have heq := (he i).symm.trans ((congrArg x h').trans (he j))
    exact hj (hc.toAdmissible.injective (mul_left_cancel₀ hh.ne' (add_left_cancel heq)))
  refine le_antisymm ((hb.sep _ _ hen).trans_eq ?_) (hr i)
  rw [he,he,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hh,hd]

lemma padded_block (hd : δ ∈ Ioo 0 σ) {f : Index n → Fin N}
    (hh : 0 < h) (he : ∀ i, x (f i) = z+h*site n δ i)
    (hr : ∀ i, b (f i) = h*radius n δ i) (i : Fin n) :
    WithinBlock x b (f (.inl i)) n := by
  refine ⟨h,z,f (.inr (false,false)),f (.inr (true,false)),f ∘ Sum.inl,hh,
    ?_,?_,?_,?_,?_,i,rfl⟩
  · simp [he,site]
  · simp only [hr,radius,Sum.elim_inr]
    rw [mul_comm h]
    exact mul_lt_mul_of_pos_right hd.2 hh
  · simp [he,site]
  · simp only [hr,radius,Sum.elim_inr]
    rw [mul_comm h]
    exact mul_lt_mul_of_pos_right hd.2 hh
  · simp [he,hr,site,radius]

theorem Sound.padded (hl : Sound t L) (ht : TestPoint t) (hn : 2 ≤ n)
    (ha : n = 42 ∨ n = 43) (hd : δ ∈ Ioo 0 σ) (v : Fin n → ℂ) :
    Cap L (Endpoints.padded hn hd v) (curve n t * ∑ i, mass v i) := by
  have hp : 0 ≤ curve n t :=
    (by norm_num [Pencil.L] : 0 ≤ Pencil.L).trans (ht.digits n ha).1.le
  refine ⟨mul_nonneg hp (Finset.sum_nonneg fun i _ => mass_nonneg v i),?_⟩
  intro N x b hx hb f z h hh he hr
  change ∀ i, x (f i) = z+h*site n δ i at he
  have hs := preserve (nearest hn hd) hb.toAdmissible hh he hr
  rw [Fintype.sum_sum_type,Finset.mul_sum]
  have hz : (∑ i : Bool × Bool, L N x b (f (.inr i)) *
      (h*(Endpoints.padded hn hd v).m (.inr i)/b (f (.inr i)))) = 0 := by
    simp [Endpoints.padded,fill]
  rw [hz,add_zero]
  refine Finset.sum_le_sum fun i _ => ?_
  have hm := (padded_block hd hh he hs i).interior hx hb.toAdmissible ha
  have hu := hl.upper hx hb (f (.inl i))
  rw [hm.level hb.pos,regularLevel,if_pos ha] at hu
  change L _ _ _ _ * (h * mass v i/b (f (.inl i))) ≤ _
  rw [hs,show radius n δ (.inl i) = 1 from rfl,mul_one,mul_div_cancel_left₀ _ hh.ne']
  exact mul_le_mul_of_nonneg_right hu (mass_nonneg _ _)

theorem Ready.progression (hs : Ready L s) (hl : Sound t L) (ht : TestPoint t)
    (ha : n = 42 ∨ n = 43) (v : Fin n → ℂ) :
    energy (grid n) (mass v) 1 + s * diag n v - curve n t * ∑ i, mass v i ≤ s*((n:ℝ)+1) := by
  let g := fun δ => energy (grid n) (mass v) 1 + s*tails v δ - curve n t * ∑ i, mass v i
  have hg : ContinuousAt g 0 :=
    (continuousAt_const.add (continuousAt_const.mul (tails_continuous v))).sub continuousAt_const
  have hw : ContinuousAt (fun δ => s*width n δ) 0 := by unfold width; fun_prop
  have h := le_of_tendsto_of_tendsto (hg.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (hw.tendsto.mono_left nhdsWithin_le_nhds) (by
      filter_upwards [Ioo_mem_nhdsGT sigma_pos] with δ hd
      have hn : 2 ≤ n := by omega
      have hh := hs _ (hl.padded ht hn ha hd v)
      rw [energy_padded,exterior_padded,length_padded] at hh
      exact hh)
  simpa [g,tails_zero,width] using h

end WeightedHilbert.Extension
