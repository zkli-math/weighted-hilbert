import WeightedHilbert.Statement
import WeightedHilbert.LowerBound

/-!
# Counterexamples in every sufficiently large dimension

Appending one sufficiently distant point with zero coefficient
preserves all the old nearest-neighbor spacings. The conclusion here
uses the insertion argument alone, with no large numerical checks.
-/
noncomputable section
open ComplexConjugate Finset
namespace WeightedHilbert

/-- Every smaller constant fails on a finite strictly increasing list. -/
theorem explicit_counterexample {c : ℝ} (hc : c < answer) :
    ∃ (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ), StrictMono x ∧ ∃ u : Fin n → ℂ,
      c * (∑ i, ‖u i‖^2 / spacing hn x i) <
        ‖∑ i, ∑ j ∈ univ.erase i, conj (u i) * u j / ((x i - x j : ℝ) : ℂ)‖ := by
  have hf : ¬ Inequality c := fun h => hc.not_ge (lower_bound (works_iff_inequality.mpr h))
  unfold Inequality at hf
  push_neg at hf
  exact hf

def Beats (c : ℝ) (n : ℕ) : Prop :=
  ∃ (hn : 2 ≤ n) (x : Fin n → ℝ), StrictMono x ∧ ∃ u : Fin n → ℂ,
    c * W (spacing hn x) u < ‖hilbertSum x u‖

lemma Beats.succ {c : ℝ} {n : ℕ} (h : Beats c n) : Beats c (n+1) := by
  obtain ⟨hn,x,hx,u,hu⟩ := h
  haveI : NeZero n := ⟨by omega⟩
  let d := spacing hn x
  have hb := nearest_spacing hn hx.injective
  let M := univ.sup' univ_nonempty (fun i => x i + d i)
  have hM (i) : x i + d i ≤ M := le_sup' (fun i => x i + d i) (mem_univ i)
  let y := Fin.snoc (α := fun _ => ℝ) x M
  let v := Fin.snoc (α := fun _ => ℂ) u 0
  have hL (i) : x i < M := lt_of_lt_of_le (lt_add_of_pos_right _ (hb.pos i)) (hM i)
  have hy : StrictMono y := by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact (lt_irrefl _ hij).elim
      | cast i => simpa only [y,Fin.snoc_castSucc,Fin.snoc_last] using hL i
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
      | cast i =>
        simp only [y,Fin.snoc_castSucc]
        exact hx (Fin.castSucc_lt_castSucc_iff.mp hij)
  have hn' : 2 ≤ n+1 := by omega
  have he := nearest_spacing hn' hy.injective
  have hd (i : Fin n) : spacing hn' y i.castSucc = d i := by
    apply le_antisymm
    · obtain ⟨j,hij,hj⟩ := hb.attains i
      have h₁ := he.sep i.castSucc j.castSucc (Fin.strictMono_castSucc.injective.ne hij)
      simp only [y,Fin.snoc_castSucc] at h₁
      exact h₁.trans_eq hj
    · apply le_inf' _ _
      intro j hj
      have hne := (mem_erase.mp hj).1
      induction j using Fin.lastCases with
      | last =>
        simp only [y,Fin.snoc_castSucc,Fin.snoc_last]
        rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (hL i))]
        exact le_sub_iff_add_le'.mpr (hM i)
      | cast j =>
        simp only [y,Fin.snoc_castSucc]
        exact hb.sep i j (fun hij => hne (congrArg Fin.castSucc hij.symm))
  have hw : W (spacing hn' y) v = W d u := by
    unfold W weight
    rw [Fin.sum_univ_castSucc]
    simp only [hd,mass,v,Fin.snoc_castSucc,Fin.snoc_last,map_zero,zero_div,add_zero]
  have hh : hilbertSum y v = hilbertSum x u := by
    unfold hilbertSum
    simp [Fin.sum_univ_castSucc,y,v]
  refine ⟨hn',y,hy,v,?_⟩
  rw [hw,hh]
  exact hu

theorem eventually_beats {c : ℝ} (hc : c < answer) :
    ∃ n₀, ∀ n ≥ n₀, Beats c n := by
  obtain ⟨n,hn,x,hx,u,hu⟩ := explicit_counterexample hc
  have h : Beats c n := by
    refine ⟨hn,x,hx,u,?_⟩
    rw [off_diagonal] at hu
    simpa only [W,weight,mass,Complex.normSq_eq_norm_sq] using hu
  refine ⟨n,?_⟩
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m hm ih => exact ih.succ

end WeightedHilbert
