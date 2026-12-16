import WeightedHilbert.MarkedGridCost
import WeightedHilbert.MarkedRounds
import WeightedHilbert.DistantPair

/-!
# The two progressions as one insertion pattern

Choose scales r and q so the weighted masses are p and 1-p. Assume
that the exterior integral and occupied length balance before moving
the pieces together. For every target below the sum of the two energies
we can afford the small losses due to padding and joining.
-/
noncomputable section
open Set Filter Topology
namespace WeightedHilbert.Insertion
open Endpoints Strings

variable {u : Fin 42 → ℂ} {v : Fin 43 → ℂ} {p c r q : ℝ}

theorem balanced_pair (hr : 0 < r) (hq : 0 < q)
    (hp : r*(∑ i, mass u i) = p) (hp' : q*(∑ i, mass v i) = 1-p)
    (hb : r*diag 42 u + q*diag 43 v = r*43 + q*44)
    (hc : c < r*energy (grid 42) (mass u) 1 + q*energy (grid 43) (mass v) 1) :
    ProportionalExample p c := by
  let L := r*43+q*44
  let A := r*energy (grid 42) (mass u) 1 + q*energy (grid 43) (mass v) 1
  let s := (|c|+1)/L
  have hL : 0 < L := by unfold L; positivity
  have hs : 0 < s := by unfold s; positivity
  have hl : c < s*L := by
    unfold s
    rw [div_mul_cancel₀ _ hL.ne']
    linarith only [le_abs_self c]
  let V := fun δ => r * tails u δ + q * tails v δ
  let W := fun δ => r * width 42 δ + q * width 43 δ
  have hv : ContinuousAt V 0 :=
    (continuousAt_const.mul (tails_continuous u)).add (continuousAt_const.mul (tails_continuous v))
  have hw : ContinuousAt W 0 := by unfold W width; fun_prop
  have hv' : V 0 = L := by unfold V; rw [tails_zero,tails_zero,hb]
  have hw' : W 0 = L := by norm_num [W,L,width]
  have h₁ : ∀ᶠ δ in 𝓝 (0:ℝ), c < s*V δ :=
    continuousAt_const.eventually_lt (continuousAt_const.mul hv) (by rwa [hv'])
  have h₂ : ∀ᶠ δ in 𝓝 (0:ℝ), c < A + s*(V δ - W δ) :=
    continuousAt_const.eventually_lt
      (continuousAt_const.add (continuousAt_const.mul (hv.sub hw))) (by
        rw [hv',hw',sub_self,mul_zero,add_zero]
        exact hc)
  have hd : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioo (0:ℝ) σ :=
    Ioo_mem_nhdsGT (by norm_num [σ])
  obtain ⟨δ,hδ,h₃,h₄⟩ := (hd.and ((h₁.and h₂).filter_mono nhdsWithin_le_nhds)).exists
  let X := padded (by decide : 2 ≤ 42) hδ u
  let Y := padded (by decide : 2 ≤ 43) hδ v
  have hx : Pieces X (∑ i, mass u i) 0 := by
    simpa only [if_true,if_neg (by decide : 42 ≠ 43)] using
      measured (by decide) hδ u (Or.inl rfl)
  have hy : Pieces Y 0 (∑ i, mass v i) := by
    simpa only [if_true,if_neg (by decide : 43 ≠ 42)] using
      measured (by decide) hδ v (Or.inr rfl)
  let B := max (c/s) (W δ + (c-A)/s)
  have he : B < r * exterior X.x X.b X.m + q * exterior Y.x Y.b Y.m := by
    unfold X Y
    rw [exterior_padded,exterior_padded]
    change B < V δ
    apply max_lt
    · rw [div_lt_iff₀ hs,mul_comm]
      exact h₃
    · rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ hs]
      linarith only [h₄]
  obtain ⟨Z,hz,hvZ,hwZ,haZ⟩ := distant_pair hx hy hr hq he
  rw [hp,hp'] at hz
  have hweight : weight Z.b Z.m = 1 := by rw [hz.2.1];ring
  unfold X Y at hwZ haZ
  rw [length_padded,length_padded] at hwZ
  rw [energy_padded,energy_padded] at haZ
  change spanLength Z.x Z.b = W δ at hwZ
  change A ≤ energy Z.x Z.m 1 at haZ
  have hi := (div_lt_iff₀ hs).mp ((le_max_left _ _).trans_lt hvZ)
  have hj := (div_lt_iff₀ hs).mp (lt_sub_iff_add_lt.mpr
    ((add_comm _ _).trans_lt ((le_max_right _ _).trans_lt hvZ)))
  refine repeat_pair hz hs (by rwa [mul_comm]) ?_ ?_
  · rw [gain,hweight,mul_one,hwZ]
    linarith only [hj,haZ]
  · rw [gain,hweight,mul_one,zero_mul]
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr (hc.trans_le haZ)) le_rfl

end WeightedHilbert.Insertion
