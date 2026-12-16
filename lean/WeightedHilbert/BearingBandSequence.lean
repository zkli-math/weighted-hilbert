import WeightedHilbert.BearingBandLimit

/-!
# Uniformity for a varying list and a varying width

All quantities, including nearest neighbors, depend on the list.
There is no lower bound on any nonzero coefficient.
-/
noncomputable section
open Filter Topology
namespace WeightedHilbert.Bearing.Band
open Mixture

variable {a μ : ℝ} {m : ℕ} {f : Tab.Data.Files}

lemma rescale {C S M W D K s : ℝ} (hw : 0 < W) (hk : 1 ≤ K) (hs : 0 < s)
    (h : |S - M| ≤ C * (K*(s/K)*W + D/(s/K)^3)) :
    |S/W - M/W| ≤ C * (s + K^3*(D/W)/s^3) := by
  have hk' : 0 < K := lt_of_lt_of_le zero_lt_one hk
  rw [← sub_div,abs_div,abs_of_pos hw]
  refine (div_le_div_of_nonneg_right h hw.le).trans_eq ?_
  field_simp

lemma positive_limit {D w z : ℕ → ℝ} {K : ℕ → ℕ}
    (hc : Crossing a μ) (hw : ∀ j, 0 < w j) (hk : ∀ j, 1 ≤ K j)
    (hd : ∀ j, 0 ≤ D j) (he : ∀ j, D j = μ*w j - z j)
    (hr : Tendsto (fun j => (K j:ℝ)^3 * (D j/w j)) atTop (𝓝 0)) :
    Tendsto (fun j => |z j|/w j) atTop (𝓝 μ) := by
  have h : Tendsto (fun j => D j/w j) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => div_nonneg (hd j) (hw j).le) (fun j => ?_) hr
    have hk' : 1 ≤ (K j:ℝ) := by exact_mod_cast hk j
    exact le_mul_of_one_le_left (div_nonneg (hd j) (hw j).le) (one_le_pow₀ hk')
  have hh := (h.const_sub μ).abs
  rw [sub_zero,abs_of_pos (by linarith only [hc.decimal.1] : 0 < μ)] at hh
  refine hh.congr' (Eventually.of_forall fun j => ?_)
  rw [he,sub_div,mul_div_cancel_right₀ _ (hw j).ne',sub_sub_cancel,abs_div,abs_of_pos (hw j)]

theorem tracking_of_checks (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (hc : Crossing a μ) {N : ℕ → ℕ} (hn : ∀ j, 2 ≤ N j)
    {x b : (j : ℕ) → Fin (N j) → ℝ} (hx : ∀ j, StrictMono (x j)) (hb : ∀ j, Nearest (x j) (b j))
    {u : (j : ℕ) → Fin (N j) → ℂ} (hu : ∀ j, u j ≠ 0) {K : ℕ → ℕ} (hk : ∀ j, 1 ≤ K j)
    (h : Tendsto (fun j => (K j:ℝ)^3 * (defect (x j) (b j) (u j) μ / W (b j) (u j)))
      atTop (𝓝 0)) :
    Tendsto (fun j => partialSum (x j) (u j) (K j) / W (b j) (u j) - prediction a (K j))
      atTop (𝓝 0) := by
  have hw (j) := W_pos (hb j).toAdmissible (hu j)
  have hd (j) := (Polar.setup hr ht hc (hn j) (hx j) (hb j)).defect_nn (u j)
  have hz := positive_limit hc hw hk hd (z := fun j => H (x j) (u j)) (fun _ => rfl) h
  obtain ⟨hp,hq,_⟩ := limiting_share hc
    (fun j => estimates_of_checks hr ht (le_trans (by decide : 1 ≤ 2) (hn j))
      (hx j) (hb j) (u j) (hu j)) hz
  let E (j) := partialSum (x j) (u j) (K j) / W (b j) (u j) -
    (blockWeight 42 (b j) (u j) * value 42 a (K j) +
     blockWeight 43 (b j) (u j) * value 43 a (K j)) / W (b j) (u j)
  have hE : Tendsto E atTop (𝓝 0) := by
    obtain ⟨C,hC,hc'⟩ := nearPairs_of_checks hr ht hc
    refine small_error hC (fun j s hs hs' => ?_) h
    have hk' : 1 ≤ (K j : ℝ) := by exact_mod_cast hk j
    have hk₀ := lt_of_lt_of_le zero_lt_one hk'
    exact rescale (hw j) hk' hs (hc' (hn j) (hx j) (hb j) (u j) (K j) _
      (hk j) (div_pos hs hk₀) ((div_le_one hk₀).mpr (hs'.trans hk')))
  refine with_weights hc hk hp hq hE ?_
  intro j
  unfold E
  ring

theorem short_negative {a μ : ℝ} (hc : Crossing a μ) {S : ℕ → ℝ} {K : ℕ → ℕ}
    (hk : ∀ j, 1 ≤ K j)
    (h : Tendsto (fun j => S j - prediction a (K j)) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, S j < -0.042 := by
  have s := prediction_bound hc (show 1 ≤ 1 by decide)
  have hs : 0 < share a := by linarith only [(share_digits hc.test).1]
  have ht : 0 < 1-share a := by linarith only [(share_digits hc.test).2]
  filter_upwards [h.eventually (gt_mem_nhds (sub_pos.mpr s.2))] with j hj
  have hm : prediction a (K j) ≤ prediction a 1 := add_le_add
    (mul_le_mul_of_nonneg_left (antitone hc (Or.inl rfl) (hk j)) hs.le)
    (mul_le_mul_of_nonneg_left (antitone hc (Or.inr rfl) (hk j)) ht.le)
  linarith only [hj,hm]

lemma full_limit {a : ℝ} {S : ℕ → ℝ} {K : ℕ → ℕ} (hk : ∀ᶠ j in atTop, 42 ≤ K j)
    (h : Tendsto (fun j => S j - prediction a (K j)) atTop (𝓝 0)) :
    Tendsto S atTop (𝓝 (prediction a 42)) := by
  have hu := h.add_const (prediction a 42)
  rw [zero_add] at hu
  refine hu.congr' ?_
  filter_upwards [hk] with j hj
  rw [prediction_stable a hj,sub_add_cancel]

end WeightedHilbert.Bearing.Band
