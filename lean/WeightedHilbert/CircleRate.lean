import WeightedHilbert.CircleGrowth

/-!
# The uniform order of the finite-frequency improvement
-/
noncomputable section
open Finset Real ComplexConjugate Filter
open scoped Classical Topology
namespace WeightedHilbert.Sieve.Fixed
open Dirichlet Rate
variable {r m N : ℕ} {A τ : ℝ} {x b : Fin r → ℝ}

/-- The construction on the line gives one direction with no finite table. -/
theorem close :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 2 ≤ r → ∀ τ : ℝ, τ ∈ Set.Icc (0:ℝ) 1 →
      answer/π - best r τ ≤ C/(log r)^4 := by
  obtain ⟨C,hC,h⟩ := Rate.finite_lower
  refine ⟨C/π,by positivity,fun r hr τ ht => ?_⟩
  have hh := div_le_div_of_nonneg_right (h r hr) pi_pos.le
  rw [sub_div,div_right_comm] at hh
  linarith only [hh,(best_bounds hr ht).1]

private lemma log_four (hr : 2 ≤ r) : 0 < (log r)^4 :=
  pow_pos (log_pos (by exact_mod_cast hr)) _

private lemma drop (K : ℕ) (hK : 2 ≤ K) (d : ℝ) (hd : 0 < d)
    (h : ∀ r : ℕ, 2 ≤ r → ∀ τ : ℝ, τ ∈ Set.Icc (0:ℝ) 1 → ∀ q : ℕ, K ≤ q → r ≤ q →
        d/(log q)^4 ≤ answer/π - best r τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r → ∀ τ : ℝ, τ ∈ Set.Icc (0:ℝ) 1 →
      c/(log r)^4 ≤ answer/π - best r τ := by
  have hk := log_four hK
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨min d (d/(log K)^4 * (log 2)^4),by positivity,fun r hr τ ht => ?_⟩
  rcases le_total K r with he|he
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) (log_four hr).le).trans
      (h r hr τ ht r he le_rfl)
  apply le_trans _ (h r hr τ ht K le_rfl he)
  rw [div_le_iff₀ (log_four hr)]
  apply (min_le_right _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ hl.le
    (log_le_log (by norm_num) (by exact_mod_cast hr)) _

theorem rate_of_checks {k : ℕ} {f : Tab.Data.Files}
    (hv : Regular.verify k = true) (hw : Tab.Data.verify f = true) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℕ, 2 ≤ r → ∀ τ : ℝ, τ ∈ Set.Icc (0:ℝ) 1 →
      c/(log r)^4 ≤ answer/π - best r τ ∧ answer/π - best r τ ≤ C/(log r)^4 := by
  obtain ⟨c,_,hc,_,hl⟩ := Rate.rate_of_checks hv hw
  let d := c/(162*π)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨K,hK,hg⟩ := growth d hd
  have strong (r : ℕ) (hr : 2 ≤ r) (τ : ℝ) (ht : τ ∈ Set.Icc (0:ℝ) 1)
      (q : ℕ) (hq : K ≤ q) (he : r ≤ q) :
      d/(log q)^4 ≤ answer/π - best r τ := by
    have hm : 2 ≤ q^3 := by
      rw [pow_succ q 2]
      exact (hr.trans he).trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
    have hs := div_le_div_of_nonneg_right (hl (q^3) hm).1 pi_pos.le
    rw [sub_div,Nat.cast_pow,Real.log_pow,show c/((↑(3:ℕ):ℝ)*log q)^4/π =
        2 * (d/(log q)^4) by unfold d;push_cast;ring] at hs
    linarith only [hs,error_bound hr ht he,hg q hq]
  obtain ⟨e,he,he'⟩ := drop K hK d hd strong
  obtain ⟨C,hC,hC'⟩ := close
  exact ⟨e,C,he,hC,fun r hr τ ht => ⟨he' r hr τ ht,hC' r hr τ ht⟩⟩

end WeightedHilbert.Sieve.Fixed
