import WeightedHilbert.ShareLoss

/-!
# A single quadratic inequality for all proportions

Interpolate the prescribed proportion with the balanced one so that
the result belongs to the neighborhood of the exact formula. This
works since the quantity to minimize is affine in the proportion.
-/
noncomputable section
open Filter Topology Set
namespace WeightedHilbert.Mixture

variable {t p q a μ r z : ℝ} {m : ℕ} {data : Tab.Data.Files}

lemma Estimates.scaled (e : Estimates z p q r) (h : Crossing a μ) (ht : TestPoint t) :
    z + (μ-tabLevel)/2*r ≤ average p t := by
  have hu : tabLevel + (μ-tabLevel)/2 ≤ curve 43 t := by
    have h₁ := h.digits.2
    have h₂ := (ht.digits 43 (Or.inr rfl)).1
    norm_num [Pencil.ε,Pencil.L,tabLevel] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  have hs : 1-p = q+r := by linarith only [e.sum]
  unfold average
  rw [hs]
  linarith only [e.cost t ht,mul_le_mul_of_nonneg_right hu e.rest]

lemma interpolate (p q t ε : ℝ) :
    average (q+ε*(p-q)) t = (1-ε)*average q t + ε*average p t := by
  unfold average
  ring

theorem quadratic (h : Crossing a μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {z p q r : ℝ}, Estimates z p q r →
      z + (μ-tabLevel)/2*r + c*(p-share a)^2 ≤ μ := by
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp (local_quadratic h)
  let ε := min (1/2:ℝ) (δ/2)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε' : 0 ≤ 1-ε := by unfold ε; linarith only [min_le_left (1/2:ℝ) (δ/2)]
  refine ⟨coefficient a/2*ε,mul_pos (half_pos (coefficient_pos h)) hε,?_⟩
  intro z p q r e
  have hb := (share_balances h.test).inside
  have hp : |p-share a| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [hb.1,hb.2,e.first,e.second,e.rest,e.sum]
  let s := share a + ε*(p-share a)
  have hs : dist s (share a) < δ := by
    rw [Real.dist_eq,show s-share a = ε*(p-share a) by unfold s; ring,abs_mul,abs_of_pos hε]
    have hh := mul_le_mul_of_nonneg_left hp hε.le
    exact lt_of_le_of_lt hh (by rw [mul_one]; unfold ε; linarith only [hδ,min_le_right (1/2:ℝ) (δ/2)])
  obtain ⟨hm,hl⟩ := he hs
  have h₁ : μ ≤ average (share a) (minimizer s) :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (minimizer s-a)^2/7)).trans (average_lower h hm.point)
  have h₂ := e.scaled h hm.point
  rw [show s-share a = ε*(p-share a) by unfold s; ring,
    show average s (minimizer s) = _ from interpolate p (share a) (minimizer s) ε] at hl
  apply (mul_le_mul_iff_right₀ hε).mp
  linarith only [hl,mul_le_mul_of_nonneg_left h₁ hε',mul_le_mul_of_nonneg_left h₂ hε.le]

theorem quadratic_of_checks (h : Crossing a μ) (hr : Regular.verify m = true)
    (ht : Tab.Data.verify data = true) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ), StrictMono x →
      ∀ u : Fin n → ℂ, u ≠ 0 →
      ‖hilbertSum x u‖ / full hn x u +
        (μ-tabLevel)/2 * ((full hn x u - part 42 hn x u - part 43 hn x u) / full hn x u) +
        c * (part 42 hn x u / full hn x u - share a)^2 ≤ μ := by
  obtain ⟨c,hc,hh⟩ := quadratic h
  refine ⟨c,hc,?_⟩
  intro n hn x hx u hu
  have hb := nearest_spacing hn hx.injective
  rw [norm_hilbertSum,full_eq,part_eq,part_eq]
  have he : W (spacing hn x) u - blockWeight 42 (spacing hn x) u -
      blockWeight 43 (spacing hn x) u = outside (spacing hn x) u := by
    rw [split_weight hb.pos]
    ring
  rw [he]
  exact hh (estimates_of_checks hr ht (by omega) hx hb u hu)

end WeightedHilbert.Mixture
