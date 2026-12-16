import WeightedHilbert.BearingBandProof
import WeightedHilbert.LimitingShare

/-!
# Limiting contribution from the first K diagonals

The width may grow provided its cube times the normalized deficit
tends to zero. The sign is opposite to that of the full sum.
-/
noncomputable section
open Filter Topology
namespace WeightedHilbert.Bearing.Band
open Mixture

variable {a μ : ℝ} {K : ℕ}

def prediction (a : ℝ) (K : ℕ) :=
  share a * value 42 a K + (1 - share a) * value 43 a K

theorem prediction_bound (hc : Crossing a μ) (hk : 1 ≤ K) :
    -0.629 < prediction a K ∧ prediction a K < -0.042 := by
  have hs : 0 < share a := by linarith only [(share_digits hc.test).1]
  have ht : 0 < 1-share a := by linarith only [(share_digits hc.test).2]
  have h := negative_sums hc (Or.inl rfl) hk
  have g := negative_sums hc (Or.inr rfl) hk
  unfold prediction
  exact ⟨by linarith only [mul_lt_mul_of_pos_left h.1 hs,mul_lt_mul_of_pos_left g.1 ht],
    by linarith only [mul_lt_mul_of_pos_left h.2 hs,mul_lt_mul_of_pos_left g.2 ht]⟩

theorem prediction_digits (hc : Crossing a μ) : -0.6275909926816 < prediction a 42 ∧
    prediction a 42 < -0.6275909926812 := by
  have h := share_digits hc.test
  have hs : 0 < share a := by linarith only [h.1]
  have ht : 0 < 1-share a := by linarith only [h.2]
  unfold prediction
  exact ⟨by linarith only [mul_lt_mul_of_pos_left (all42 hc).1 hs,
          mul_lt_mul_of_pos_left (all43 hc).1 ht,h.2],
    by linarith only [mul_lt_mul_of_pos_left (all42 hc).2 hs,
          mul_lt_mul_of_pos_left (all43 hc).2 ht,h.1]⟩

theorem prediction_stable (a : ℝ) (hk : 42 ≤ K) :
    prediction a K = prediction a 42 := by
  rw [prediction,complete (Or.inl rfl) hk,complete (Or.inr rfl) hk,prediction]

lemma small_error {C : ℝ} {E R : ℕ → ℝ}
    (hC : 0 < C) (h : ∀ k, ∀ s : ℝ, 0 < s → s ≤ 1 → |E k| ≤ C * (s + R k / s^3))
    (hr : Tendsto R atTop (𝓝 0)) : Tendsto E atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let s := min 1 (ε/(2*C))
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1 := min_le_left _ _
  have he : C*(s+0/s^3) < ε := by
    have h₁ := (le_div_iff₀ (by positivity : 0 < 2*C)).mp
      (show s ≤ ε/(2*C) from min_le_right _ _)
    rw [zero_div,add_zero]
    linarith only [h₁,hε]
  have hlim := ((hr.div_const (s^3)).const_add s).const_mul C
  filter_upwards [hlim.eventually (gt_mem_nhds he)] with k hk
  rw [Real.dist_eq,sub_zero]
  exact (h k s hs hs').trans_lt hk

lemma change_weights {p q c d : ℝ} (hp : |c| ≤ 1) (hq : |d| ≤ 1) :
    |p*c + q*d| ≤ |p| + |q| := by
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hp)
    (mul_le_of_le_one_right (abs_nonneg _) hq)

lemma with_weights {p q s e : ℕ → ℝ} {k : ℕ → ℕ}
    (hc : Crossing a μ) (hk : ∀ j, 1 ≤ k j)
    (hp : Tendsto p atTop (𝓝 (share a))) (hq : Tendsto q atTop (𝓝 (1 - share a)))
    (he : Tendsto e atTop (𝓝 0))
    (hs : ∀ j, s j = e j + (p j * value 42 a (k j) + q j * value 43 a (k j))) :
    Tendsto (fun j => s j - prediction a (k j)) atTop (𝓝 0) := by
  have hb (n) (hn : n = 42 ∨ n = 43) (j) : |value n a (k j)| ≤ 1 := by
    obtain ⟨hl,hu⟩ := negative_sums hc hn (hk j)
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
  have hz := he.abs.add (((hp.sub_const (share a)).abs).add ((hq.sub_const (1-share a)).abs))
  simp only [sub_self,abs_zero,add_zero] at hz
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero (fun _ => abs_nonneg _) (fun j => ?_) hz
  simp only [Function.comp_apply,hs,prediction]
  rw [show ∀ x y z p q d c : ℝ, x + (y*c + z*d) - (p*c + q*d) =
    x + ((y-p)*c+(z-q)*d) from by intros;ring]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (change_weights
    (hb 42 (Or.inl rfl) j) (hb 43 (Or.inr rfl) j)))

end WeightedHilbert.Bearing.Band
