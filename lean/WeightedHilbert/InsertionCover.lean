import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import WeightedHilbert.Identities

/-!
# Covering the exterior in the insertion argument

The Besicovitch covering theorem gives a disjoint family of intervals carrying
the exterior integral. Only finite subfamilies will be used to insert copies.
The passage to the limit concerns ordinary sums of integrals.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace WeightedHilbert.Insertion

/-- A finite configuration with prescribed admissible radii and nonnegative masses. -/
structure Family (I : Type) where
  x : I → ℝ
  b : I → ℝ
  m : I → ℝ
  adm : Admissible x b
  nn : ∀ i, 0 ≤ m i

/-- Affine coordinates and the lower bound on the old density. -/
structure Cell where
  center : ℝ
  scale : ℝ
  level : ℝ
  scale_pos : 0 < scale
  level_pos : 0 < level

def Cell.region (p : Cell) (R : ℝ) : Set ℝ := closedBall p.center (p.scale * R)

def Cell.pull (p : Cell) (z : ℝ) : ℝ := (z - p.center) / p.scale

def Cell.push (p : Cell) (z : ℝ) : ℝ := p.center + p.scale * z

variable {I T : Type} [Fintype I]

/-- The region around each copy is a subset of the old exterior.
Inside it, the old density lies between the chosen level and d times that level. -/
structure Packing (X : Family I) (R d : ℝ) (p : T → Cell) : Prop where
  outside : ∀ i, (p i).region R ⊆ (occupied X.x X.b)ᶜ
  bounds : ∀ i, ∀ z ∈ (p i).region R,
    (p i).level ≤ density X.x X.m z ∧ density X.x X.m z ≤ d * (p i).level
  disj : ∀ ⦃i j⦄, i ≠ j → Disjoint ((p i).region R) ((p j).region R)

theorem Packing.restrict {X : Family I} {R d : ℝ} {p : T → Cell}
    (h : Packing X R d p) (s : Finset T) :
    Packing X R d (fun t : s => p t.val) where
  outside t := h.outside t.val
  bounds t := h.bounds t.val
  disj _ _ hij := h.disj (fun he => hij (Subtype.ext he))

private theorem away_endpoints (x b : I → ℝ) :
    ∀ᵐ z : ℝ, ∀ i, |z - x i| ≠ b i := by
  rw [ae_all_iff]
  intro i
  have ha : ∀ᵐ z : ℝ, z ∉ ({x i + b i} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  have hb : ∀ᵐ z : ℝ, z ∉ ({x i - b i} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  filter_upwards [ha, hb] with z hz hz' he
  rcases le_total 0 (z - x i) with h | h
  · rw [abs_of_nonneg h] at he
    exact hz (show z = x i + b i by linarith)
  · rw [abs_of_nonpos h] at he
    exact hz' (show z = x i - b i by linarith)

/-- Every point where the density is positive in the strict exterior
has arbitrarily short intervals on which its relative oscillation is small. -/
private theorem local_levels (X : Family I) (d : ℝ) (hd : 1 < d)
    (hcont : ∀ z ∈ (occupied X.x X.b)ᶜ, ContinuousAt (density X.x X.m) z)
    (y : ℝ) (hy : (∀ i, X.b i < |y - X.x i|) ∧ 0 < density X.x X.m y) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ z in 𝓝 y, z ∈ (occupied X.x X.b)ᶜ ∧
      s ≤ density X.x X.m z ∧ density X.x X.m z ≤ d * s := by
  have hd0 : 0 < d := zero_lt_one.trans hd
  obtain ⟨s, hlo, hhi⟩ := exists_between (div_lt_self hy.2 hd)
  refine ⟨s, (div_pos hy.2 hd0).trans hlo, ?_⟩
  have hmem : y ∈ (occupied X.x X.b)ᶜ := by
    rintro ⟨i, hi⟩
    exact (hy.1 i).asymm hi
  have hfar : ∀ᶠ z in 𝓝 y, ∀ i, X.b i < |z - X.x i| := by
    rw [eventually_all]
    intro i
    exact continuousAt_const.eventually_lt
      (continuousAt_id.sub continuousAt_const).abs (hy.1 i)
  have hupper : density X.x X.m y < d * s := by
    rw [mul_comm]
    exact (div_lt_iff₀ hd0).mp hlo
  have hc := hcont y hmem
  filter_upwards [hfar, continuousAt_const.eventually_lt hc hhi,
    hc.eventually_lt continuousAt_const hupper] with z hz h1 h2
  refine ⟨?_, h1.le, h2.le⟩
  rintro ⟨i, hi⟩
  exact (hz i).asymm hi

/-- A uniform estimate for every finite packing passes to the whole exterior.
Sites with no positive mass contribute zero and need no separate convention. -/
theorem exterior_of_packings (X : Family I) (R d k B : ℝ) (hR : 0 < R) (hd : 1 < d)
    (hmeas : MeasurableSet (occupied X.x X.b))
    (hcont : ∀ z ∈ (occupied X.x X.b)ᶜ, ContinuousAt (density X.x X.m) z)
    (hnn : ∀ z, 0 ≤ density X.x X.m z)
    (hint : IntegrableOn (density X.x X.m) (occupied X.x X.b)ᶜ)
    (hfin : ∀ {T : Type} [Fintype T] (p : T → Cell), Packing X R d p →
      k * (∑ i, ∫ z in (p i).region R, density X.x X.m z) ≤ B) :
    k * exterior X.x X.b X.m ≤ B := by
  classical
  let G := {z : ℝ | (∀ i, X.b i < |z - X.x i|) ∧ 0 < density X.x X.m z}
  let rad := fun y : ℝ => {r : ℝ | ∃ s : ℝ, 0 < s ∧ ∀ z ∈ closedBall y r,
    z ∈ (occupied X.x X.b)ᶜ ∧ s ≤ density X.x X.m z ∧ density X.x X.m z ≤ d * s}
  have fine : ∀ y ∈ G, ∀ δ > 0, (rad y ∩ Ioo 0 δ).Nonempty := by
    intro y hy δ hδ
    obtain ⟨s, hs, he⟩ := local_levels X d hd hcont y hy
    obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.eventually_iff.mp he
    obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hε hδ)
    refine ⟨r, ⟨s, hs, fun z hz => hsub (closedBall_subset_closedBall
      (lt_min_iff.mp hr').1.le hz)⟩, hr, (lt_min_iff.mp hr').2⟩
  obtain ⟨t, r, hct, _, hr, hcov, hdis⟩ :=
    Besicovitch.exists_disjoint_closedBall_covering_ae volume rad G fine
      (fun _ => 1) (fun _ _ => zero_lt_one)
  haveI : Countable t := hct.to_subtype
  have hs : ∀ y : t, ∃ s : ℝ, 0 < s ∧ ∀ z ∈ closedBall y.val (r y.val),
      z ∈ (occupied X.x X.b)ᶜ ∧ s ≤ density X.x X.m z ∧ density X.x X.m z ≤ d * s :=
    fun y => (hr y.val y.property).1
  choose s hsp hlocal using hs
  let p : t → Cell := fun y => ⟨y.val, r y.val / R, s y,
    div_pos (hr y.val y.property).2.1 hR, hsp y⟩
  have heq (y : t) : (p y).region R = closedBall y.val (r y.val) := by
    simp only [Cell.region, p, div_mul_cancel₀ _ hR.ne']
  have pack : Packing X R d p := by
    constructor
    · intro i z hz
      exact (hlocal i z ((heq i) ▸ hz)).1
    · intro i z hz
      exact (hlocal i z ((heq i) ▸ hz)).2
    · intro i j hij
      rw [heq, heq]
      exact hdis i.property j.property (fun h => hij (Subtype.ext h))
  let S := ⋃ i : t, (p i).region R
  have hsub : S ⊆ (occupied X.x X.b)ᶜ := iUnion_subset pack.outside
  have hms : MeasurableSet S := MeasurableSet.iUnion (fun _ => measurableSet_closedBall)
  have hext : exterior X.x X.b X.m = ∫ z in S, density X.x X.m z := by
    unfold exterior
    rw [← integral_indicator hmeas.compl, ← integral_indicator hms]
    apply integral_congr_ae
    filter_upwards [away_endpoints X.x X.b, measure_eq_zero_iff_ae_notMem.mp hcov]
      with z haway hcover
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz, indicator_of_mem (hsub hz)]
    rw [indicator_of_notMem hz]
    by_cases hout : z ∈ (occupied X.x X.b)ᶜ
    · rw [indicator_of_mem hout]
      refine le_antisymm (le_of_not_gt fun hpos => ?_) (hnn z)
      have hG : z ∈ G := by
        refine ⟨fun i => lt_of_le_of_ne (le_of_not_gt fun hlt => hout ⟨i, hlt⟩)
          (Ne.symm (haway i)), hpos⟩
      apply hcover
      refine ⟨hG, fun h => hz ?_⟩
      obtain ⟨y, hy, hym⟩ := mem_iUnion₂.mp h
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, by rw [heq]; exact hym⟩
    · rw [indicator_of_notMem hout]
  rw [hext]
  have hsum : HasSum (fun i : t => ∫ z in (p i).region R, density X.x X.m z)
      (∫ z in S, density X.x X.m z) :=
    hasSum_integral_iUnion (fun _ => measurableSet_closedBall) pack.disj (hint.mono_set hsub)
  apply le_of_tendsto' (hsum.const_mul k)
  intro F
  rw [← Finset.sum_coe_sort F (fun i => ∫ z in (p i).region R, density X.x X.m z)]
  exact hfin _ (pack.restrict F)

end WeightedHilbert.Insertion
