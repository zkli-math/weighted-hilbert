import WeightedHilbert.BearingLocalBound

/-!
# Keeping every diagonal up to a subexponential cutoff

As long as log(2K) grows more slowly than the inverse fourth root of
the relative deficit, the two progression models predict the entire
signed sum of the first K diagonals.
-/
noncomputable section
open Filter Topology
namespace WeightedHilbert.Bearing.Band.Local
open Mixture

variable {a μ : ℝ} {m : ℕ} {f : Tab.Data.Files}

lemma vanish {C : ℝ} {E R : ℕ → ℝ} (hC : 0 < C)
    (h : ∀ k, ∀ t : ℝ, 0 < t → t ≤ 1 → |E k| ≤ C * (t + R k / t^7))
    (hr : Tendsto R atTop (𝓝 0)) : Tendsto E atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let t := min 1 (ε/(2*C))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := min_le_left _ _
  have he : C*(t+0/t^7) < ε := by
    have h₁ := (le_div_iff₀ (by positivity : 0 < 2*C)).mp
      (show t ≤ ε/(2*C) from min_le_right _ _)
    rw [zero_div,add_zero]
    linarith only [h₁,hε]
  have hlim := ((hr.div_const (t^7)).const_add t).const_mul C
  filter_upwards [hlim.eventually (gt_mem_nhds he)] with k hk
  rw [Real.dist_eq,sub_zero]
  exact (h k t ht ht').trans_lt hk

lemma normalize {C S M W D L t : ℝ} (hw : 0 < W)
    (h : |S - M| ≤ C * (t*W + L^4*D/t^7)) :
    |S/W - M/W| ≤ C * (t + L^4*(D/W)/t^7) := by
  rw [← sub_div,abs_div,abs_of_pos hw]
  refine (div_le_div_of_nonneg_right h hw.le).trans_eq ?_
  rw [mul_div_assoc,add_div,mul_div_cancel_right₀ _ hw.ne']
  ring

theorem tracking (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (hc : Crossing a μ) {N : ℕ → ℕ} (hn : ∀ j, 2 ≤ N j)
    {x b : (j : ℕ) → Fin (N j) → ℝ} (hx : ∀ j, StrictMono (x j)) (hb : ∀ j, Nearest (x j) (b j))
    {u : (j : ℕ) → Fin (N j) → ℂ} (hu : ∀ j, u j ≠ 0) {K : ℕ → ℕ} (hk : ∀ j, 1 ≤ K j)
    (h : Tendsto (fun j => lengthLog (K j)^4 * (defect (x j) (b j) (u j) μ / W (b j) (u j)))
      atTop (𝓝 0)) :
    Tendsto (fun j => partialSum (x j) (u j) (K j) / W (b j) (u j) - prediction a (K j))
      atTop (𝓝 0) := by
  have hw (j) := W_pos (hb j).toAdmissible (hu j)
  have hd (j) := (Polar.setup hr ht hc (hn j) (hx j) (hb j)).defect_nn (u j)
  have hz := positive_limit hc hw (K := fun _ => 1) (fun _ => le_rfl)
    hd (z := fun j => H (x j) (u j)) (fun _ => rfl) (by
      simp only [Nat.cast_one,one_pow,one_mul]
      exact squeeze_zero (fun j => div_nonneg (hd j) (hw j).le) (fun j =>
        le_mul_of_one_le_left (div_nonneg (hd j) (hw j).le) (one_le_pow₀ (length_le (hk j)))) h)
  obtain ⟨hp,hq,_⟩ := limiting_share hc
    (fun j => estimates_of_checks hr ht (le_trans (by decide : 1 ≤ 2) (hn j))
      (hx j) (hb j) (u j) (hu j)) hz
  let E (j) := partialSum (x j) (u j) (K j) / W (b j) (u j) -
    (blockWeight 42 (b j) (u j) * value 42 a (K j) +
     blockWeight 43 (b j) (u j) * value 43 a (K j)) / W (b j) (u j)
  have hE : Tendsto E atTop (𝓝 0) := by
    obtain ⟨C,hC,hc'⟩ := estimate_of_checks hr ht hc
    refine vanish hC (fun j t h₁ h₂ => ?_) h
    exact normalize (hw j) (hc' (hk j) (hn j) (hx j) (hb j) (u j) t h₁ h₂)
  refine with_weights hc hk hp hq hE ?_
  intro j
  unfold E
  ring

end WeightedHilbert.Bearing.Band.Local
