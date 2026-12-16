import WeightedHilbert.FiniteAdd
import WeightedHilbert.FiniteCompact

/-!
# Attainment for each fixed size

The singleton starts the induction with any positive radius. From
size two on, we can use the actual nearest spacings throughout.
-/
noncomputable section
open Finset ComplexConjugate
open scoped Classical
namespace WeightedHilbert.FixedSize
open Rate
variable {n m : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {δ : ℝ}

theorem strict (hn : 1 ≤ n) : finiteConstant n < finiteConstant (n+1) := by
  induction n,hn using Nat.le_induction with
  | base =>
    have hb : Admissible (fun _ : Fin 1 => (0:ℝ)) (fun _ => 1) := by
      refine ⟨fun _ => one_pos,?_⟩
      intro i j h
      exact (h (Subsingleton.elim _ _)).elim
    exact increase hb (u := fun _ => 1) (by intro h; simpa using congrFun h 0) le_rfl
      (by rw [one_eq,zero_mul]; exact norm_nonneg _)
  | succ m hm ih =>
    have hg : finiteConstant (m+1-1) < finiteConstant (m+1) := by simpa using ih
    obtain ⟨x,b,u,_,hb,hu,he⟩ := attained_of_gap (by omega) hg
    exact increase hb.toAdmissible hu (by omega)
      ((le_div_iff₀ (W_pos hb.toAdmissible hu)).mp he.ge)

theorem prev_strict (hn : 2 ≤ n) : finiteConstant (n-1) < finiteConstant n := by
  simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using strict (show 1 ≤ n-1 by omega)

theorem maximum (hn : 2 ≤ n) : IsGreatest (ratiosOf n) (finiteConstant n) :=
  ⟨attained_of_gap hn (prev_strict hn), fun _ hr => le_csSup (bounded_ratios n) hr⟩

lemma delete_zero (hn : 2 ≤ n) (hb : Admissible x b) {i : Fin n} (hi : u i = 0) :
    ‖hilbertSum x u‖ ≤ finiteConstant (n-1) * W b u := by
  let s := ({i} : Finset (Fin n))ᶜ
  have hs : s.card ≤ n-1 := by simp [s,card_compl]
  have hw : W b u = ∑ j ∈ s, mass u j / b j := by
    have hh := sum_add_sum_compl ({i} : Finset (Fin n)) fun j => mass u j / b j
    simpa [W,weight,s,mass,hi] using hh.symm
  have he : hilbertSum x u = pairPart x u s s := by
    rw [pair_sum x u {i}]
    simp [s,pairPart,term,hi]
  rw [he,hw]
  exact part_bound hb u _ (by omega) hs

theorem every_nonzero (hn : 2 ≤ n) (hb : Admissible x b) (hu : u ≠ 0)
    (he : ‖hilbertSum x u‖ / W b u = finiteConstant n) (i : Fin n) : u i ≠ 0 := by
  intro hi
  have hh := (div_le_iff₀ (W_pos hb hu)).mpr (delete_zero hn hb hi)
  rw [he] at hh
  exact (prev_strict hn).not_ge hh

/-- There is a maximizing list on which every gap has been closed. -/
theorem closed_max (hn : 2 ≤ n) :
    ∃ (x b : Fin n → ℝ) (u : Fin n → ℂ), StrictMono x ∧ Nearest x b ∧
      ClosedGaps n x b ∧ (∀ i, u i ≠ 0) ∧ ‖hilbertSum x u‖ / W b u = finiteConstant n := by
  obtain ⟨x,b,u,hx,hb,hu,he⟩ := (maximum hn).1
  obtain ⟨y,hy,hyb,hyc,hxy⟩ :=
    Compression.exists_closed phaseIdentity phaseMaximum hx hb (mass_nonneg u)
  obtain ⟨v,hv,hm⟩ := phaseMaximum y (mass u) (mass_nonneg u) 0
  have hw : W b v = W b u := by rw [W,hv,W]
  have hp := W_pos hb.toAdmissible hu
  have hv' : v ≠ 0 := by
    rintro rfl
    simp [W,weight,mass] at hw
    exact hp.ne hw
  have hh := (phaseIdentity y hy.injective v 0 le_rfl).2 hm
  simp only [phase,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero,hv] at hh
  have h : ‖hilbertSum y v‖ / W b v = finiteConstant n := by
    refine le_antisymm ((maximum hn).2 ⟨y,b,v,hy,hyb,hv',rfl⟩) ?_
    rw [← he,hw,norm_hilbertSum,norm_hilbertSum]
    apply div_le_div_of_nonneg_right _ hp.le
    exact (((abs_H_le_energy phaseIdentity phaseMaximum hx.injective u).trans hxy).trans_eq hh).trans
      (le_abs_self _)
  exact ⟨y,b,v,hy,hyb,hyc,every_nonzero hn hyb.toAdmissible hv' h,h⟩

end WeightedHilbert.FixedSize
