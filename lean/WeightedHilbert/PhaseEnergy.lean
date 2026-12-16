import WeightedHilbert.PhaseLaws
/-!
# The entropy identity for all finite data

Section 2. The site and background integrals are combined with their exact
weights. No support restriction or positivity assumption on a mass is needed.
-/
noncomputable section
open MeasureTheory ComplexConjugate Filter Topology
open scoped BigOperators
namespace WeightedHilbert.Phase
variable {ι : Type} [Fintype ι]

private lemma log_piece {d s : ℝ} (hd : 0 ≤ d) (hs : d ≤ s) :
    d * Real.log (s / d) = d * Real.log s - phi d := by
  unfold phi
  rcases hd.eq_or_lt with h | h
  · simp [← h]
  · rw [Real.log_div (h.trans_le hs).ne' h.ne', mul_sub]

private lemma log_background {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) :
    s * Real.log (1 + d / s) = s * Real.log (s + d) - phi s := by
  rcases hs.eq_or_lt with h | h
  · simp [← h, phi]
  · have hh := log_piece h.le (le_add_of_nonneg_right hd)
    rwa [add_div, div_self h.ne'] at hh

/-- This holds pointwise with the totalized conventions for quotients. -/
lemma entropy_split (x : ι → ℝ) (u : ι → ℂ) (r y : ℝ) :
    entropy x (mass u) (r ^ 2) y =
      r ^ 2 * Real.log (1 + density x (mass u) y / r ^ 2) +
      ∑ i, mass u i * siteLog x u r i y := by
  have hp (i : ι) : 0 ≤ pole x (mass u) i y :=
    div_nonneg (mass_nonneg u i) (sq_nonneg _)
  have hsite (i : ι) :
      mass u i * siteLog x u r i y =
      pole x (mass u) i y * Real.log (r ^ 2 + density x (mass u) y) - phi (pole x (mass u) i y) := by
    have hd : pole x (mass u) i y ≤ density x (mass u) y :=
      Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
    rw [← log_piece (hp i) (hd.trans (le_add_of_nonneg_left (sq_nonneg r)))]
    unfold siteLog pole
    ring
  rw [log_background (sq_nonneg r) (density_nonneg x (mass_nonneg u) y)]
  simp_rw [hsite]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  unfold entropy density phi
  ring

private lemma weighted_site (hs : SiteLaw) {x : ι → ℝ} (hx : Function.Injective x)
    {u : ι → ℂ} {r : ℝ} (hr : 0 ≤ r) (hm : IsPhaseMax x r u) (i : ι) :
    Integrable (fun y => mass u i * siteLog x u r i y) ∧
    (∫ y, mass u i * siteLog x u r i y) =
      2 * Real.pi * (mass u i * (cauchy x u r (x i) / u i).re) := by
  by_cases hi : u i = 0
  · simp [mass, hi]
  obtain ⟨hint, hval⟩ := hs x hx u r hr hm i hi
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul, hval]
  ring

private lemma weighted_background (hb : BackgroundLaw) {x : ι → ℝ} (hx : Function.Injective x)
    {u : ι → ℂ} {r : ℝ} (hr : 0 ≤ r) (hm : IsPhaseMax x r u) :
    Integrable (fun y => r ^ 2 * Real.log (1 + density x (mass u) y / r ^ 2)) ∧
    (∫ y, r ^ 2 * Real.log (1 + density x (mass u) y / r ^ 2)) =
      2 * Real.pi * (r * (∑ i, u i).re) := by
  rcases hr.eq_or_lt with he | h
  · subst r
    simp
  obtain ⟨hint, hval⟩ := hb x hx u r h hm
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul, hval]
  field_simp

theorem energy_of_max (hs : SiteLaw) (hb : BackgroundLaw) {x : ι → ℝ}
    (hx : Function.Injective x) {u : ι → ℂ} {r : ℝ} (hr : 0 ≤ r) (hm : IsPhaseMax x r u) :
    Integrable (entropy x (mass u) (r ^ 2)) ∧
    energy x (mass u) (r ^ 2) = phase x r u := by
  have hi (i : ι) (_ : i ∈ Finset.univ) := (weighted_site hs hx hr hm i).1
  have hv (i : ι) := (weighted_site hs hx hr hm i).2
  have hsum := integrable_finset_sum Finset.univ hi
  obtain ⟨hint, hval⟩ := weighted_background hb hx hr hm
  have hsplit := funext (entropy_split x u r)
  constructor
  · rw [hsplit]
    exact hint.add hsum
  · unfold energy phase
    rw [hsplit, integral_add hint hsum, hval, integral_finset_sum Finset.univ hi]
    simp_rw [hv]
    rw [← Finset.mul_sum, sum_weighted_regular]
    have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
    ring

/-- Maximizing once gives integrability for all vectors with those masses. -/
theorem phaseIdentity (hlog : NormalizedLog) : PhaseIdentity := by
  intro I inst x hx u r hr
  have hs : SiteLaw := siteLaw hlog
  have hb : BackgroundLaw := backgroundLaw hlog
  constructor
  · obtain ⟨v, hv, hm⟩ := phaseMaximum x (mass u) (mass_nonneg u) r
    rw [← hv]
    exact (energy_of_max hs hb hx hr hm).1
  · intro hm
    exact (energy_of_max hs hb hx hr hm).2

end WeightedHilbert.Phase
