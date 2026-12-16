import WeightedHilbert.Insertion
import WeightedHilbert.Phase

/-!
# Inserting one pattern a finite number of times

The same packing can improve two affine functionals at once. As long
as the smaller one is nonpositive their difference bounds the available
exterior integral below. This turns the insertion argument into a
procedure with finitely many rounds.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace WeightedHilbert.Insertion

variable {J : Type} [Fintype J] {s t c d R : ℝ}

/-- The gain with unit background, before restriction to a bounded interval. -/
def gain (Y : Family J) (c t : ℝ) : ℝ :=
  energy Y.x Y.m 1 - c * weight Y.b Y.m +
    t * (exterior Y.x Y.b Y.m - spanLength Y.x Y.b)

/-- The gain inside the cell, with an allowance for variation of the old density. -/
def localGain (Y : Family J) (c t d R : ℝ) : ℝ :=
  (∫ z in closedBall 0 R, Y.score t 1 d z) - c * weight Y.b Y.m

private theorem eventual_gain (Y : Family J) (h : 0 < gain Y c t) :
    ∀ᶠ d in 𝓝[>] (1 : ℝ), ∀ᶠ R in atTop, 0 < localGain Y c t d R := by
  let f (d : ℝ) := energy Y.x Y.m 1 +
    t * (exterior Y.x Y.b Y.m - d * spanLength Y.x Y.b)
  have he : c * weight Y.b Y.m < f 1 := by
    unfold f
    unfold gain at h
    linarith
  have hc : ContinuousAt f 1 := by unfold f; fun_prop
  filter_upwards [(continuousAt_const.eventually_lt hc he).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 1))] with d hd
  have ht : Tendsto (fun R : ℝ => ∫ z in closedBall 0 R, Y.score t 1 d z)
      atTop (𝓝 (f d)) := by
    unfold f
    rw [← Y.integral_score phaseIdentity phaseMaximum t d zero_le_one]
    exact (aecover_closedBall tendsto_id).integral_tendsto_of_countably_generated
      (Y.integrable_score phaseIdentity phaseMaximum t d zero_le_one)
  filter_upwards [ht.eventually (lt_mem_nhds hd)] with R hR
  exact sub_pos.mpr hR

/-- Two strict gains persist with the same cell geometry. -/
theorem common_gain (Y : Family J) (hs : 0 < gain Y c s) (ht : 0 < gain Y c t) :
    ∃ d R : ℝ, 1 < d ∧ 0 < R ∧ occupied Y.x Y.b ⊆ closedBall 0 R ∧
      0 < localGain Y c s d R ∧ 0 < localGain Y c t d R := by
  have ha : ∀ᶠ d in 𝓝[>] (1 : ℝ), 1 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,h₁,h₂⟩ := (ha.and ((eventual_gain Y hs).and (eventual_gain Y ht))).exists
  obtain ⟨R₀,hsub⟩ := (isBounded_iff_subset_closedBall (0 : ℝ)).mp
    (occupied_bounded Y.x Y.b)
  obtain ⟨R,hR,hR₀,h₁,h₂⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and ((eventually_ge_atTop R₀).and (h₁.and h₂))).exists
  exact ⟨d,R,hd,hR,hsub.trans (closedBall_subset_closedBall hR₀),h₁,h₂⟩

/-- The index set changes at each insertion. -/
structure State where
  I : Type
  fin : Fintype I
  family : Family I

attribute [instance] State.fin

def State.V (X : State) : ℝ := exterior X.family.x X.family.b X.family.m

def F (X : State) (c t : ℝ) : ℝ :=
  energy X.family.x X.family.m 0 + t * X.V -
    c * weight X.family.b X.family.m

/-- One round consists of finitely many simultaneous copies. The old
sites, masses and auxiliary radii stay fixed. -/
def Next (Y : Family J) (X Z : State) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (p : T → Cell) (R d : ℝ)
    (pack : Packing X.family R d p) (hY : occupied Y.x Y.b ⊆ closedBall 0 R),
    0 < R ∧ 1 < d ∧ Z = ⟨_,inferInstance,pack.insertAll Y hY⟩

/-- Zero or more finite rounds using the same pattern. -/
def Reach (Y : Family J) : State → State → Prop := Relation.ReflTransGen (Next Y)

variable {X : State}

/-- A finite collection of disjoint cells captures more than half of V. -/
theorem cover_half (hp : 0 < X.V) (hR : 0 < R) (hd : 1 < d) :
    ∃ (T : Type) (_ : Fintype T) (p : T → Cell), Packing X.family R d p ∧
    X.V/2 < ∑ i, ∫ z in (p i).region R, density X.family.x X.family.m z := by
  by_contra! h
  have hc : ∀ z ∈ (occupied X.family.x X.family.b)ᶜ,
      ContinuousAt (density X.family.x X.family.m) z := by
    intro z hz
    apply density_continuousAt
    intro i he
    exact hz (he.symm ▸ X.family.site_mem i)
  have hb : 1 * X.V ≤ X.V / 2 := by
    apply exterior_of_packings X.family R d 1 (X.V/2) hR hd
      (occupied_measurable _ _) hc (density_nonneg _ X.family.nn)
      (density_integrableOn_exterior X.family.adm X.family.m)
    intro T inst p pack
    rw [one_mul]
    exact h T inst p pack
  linarith

variable {T : Type} [Fintype T] {p : T → Cell}

theorem pack_gain (Y : Family J)
    (pack : Packing X.family R d p) (hY : occupied Y.x Y.b ⊆ closedBall 0 R)
    (ht : 0 ≤ t) :
    F X c t + localGain Y c t d R * (∑ i, (p i).scale * (p i).level) ≤
      F ⟨_,inferInstance,pack.insertAll Y hY⟩ c t := by
  have h := pack.integral_insertAll Y hY phaseIdentity phaseMaximum ht
  rw [← Finset.sum_mul] at h
  simp only [F,State.V,pack.weight_insertAll Y hY,← Finset.sum_mul,localGain]
  linarith only [h]

/-- One round increases both F values by a uniform positive multiple of V. -/
theorem next_gain (Y : Family J) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h₁ : 0 < gain Y c s) (h₂ : 0 < gain Y c t) :
    ∃ k : ℝ, 0 < k ∧ ∀ X : State, 0 < X.V → ∃ Z : State, Next Y X Z ∧
      F X c s + k * X.V ≤ F Z c s ∧ F X c t + k * X.V ≤ F Z c t := by
  obtain ⟨d,R,hd,hR,hY,hi,hj⟩ := common_gain Y h₁ h₂
  have hd' := zero_lt_one.trans hd
  let g := min (localGain Y c s d R) (localGain Y c t d R)
  have hg : 0 < g := lt_min hi hj
  have hb : 0 < 2 * R * d := by positivity
  refine ⟨g / (2*(2*R*d)),by positivity,?_⟩
  intro X hp
  obtain ⟨T,inst,p,pack,hcov⟩ := cover_half hp hR hd
  let q := ∑ i, (p i).scale * (p i).level
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ =>
    mul_nonneg (p i).scale_pos.le (p i).level_pos.le
  have hcov' : X.V/2 ≤ 2*R*d*q := hcov.le.trans (by
    unfold q
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => pack.integral_density_le i hR))
  have hf : g / (2*(2*R*d)) * X.V ≤ g*q := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hcov' hg.le]
  refine ⟨⟨_,inferInstance,pack.insertAll Y hY⟩,⟨T,inst,p,R,d,pack,hY,hR,hd,rfl⟩,?_,?_⟩
  · exact (add_le_add le_rfl (hf.trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hq))).trans
        (pack_gain Y pack hY hs)
  · exact (add_le_add le_rfl (hf.trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hq))).trans
        (pack_gain Y pack hY ht)


/-- A single pattern takes a positive value of F at s to one at t.
For the contradiction, as long as F at t is nonpositive, V is bounded
below uniformly and the gain at each round is bounded away from zero. -/
theorem transfer (Y : Family J) (ht : 0 ≤ t) (hts : t < s)
    (h₁ : 0 < gain Y c s) (h₂ : 0 < gain Y c t) (hX : 0 < F X c s) :
    ∃ Z : State, Reach Y X Z ∧ 0 < F Z c t := by
  obtain ⟨k,hk,hnext⟩ := next_gain Y (ht.trans hts.le) ht h₁ h₂
  let v := F X c s / (s-t)
  have hv : 0 < v := div_pos hX (sub_pos.mpr hts)
  by_contra! bad
  have aux : ∀ n : ℕ, ∃ Z : State, Reach Y X Z ∧ F X c s ≤ F Z c s ∧
      F X c t + n * (k*v) ≤ F Z c t := by
    intro n
    induction n with
    | zero => exact ⟨X,Relation.ReflTransGen.refl,le_rfl,by simp⟩
    | succ n ih =>
      obtain ⟨Z,hZ,hZs,hZt⟩ := ih
      have hvZ : v ≤ Z.V := by
        apply (div_le_iff₀ (sub_pos.mpr hts)).mpr
        have he : Z.V * (s-t) = F Z c s - F Z c t := by unfold F; ring
        rw [he]
        linarith only [bad Z hZ,hZs]
      obtain ⟨U,hU,hUs,hUt⟩ := hnext Z (hv.trans_le hvZ)
      have hg := mul_le_mul_of_nonneg_left hvZ hk.le
      refine ⟨U,Relation.ReflTransGen.tail hZ hU,?_,?_⟩
      · linarith only [hg,hZs,hUs,mul_pos hk hv]
      · push_cast
        linarith only [hg,hZt,hUt]
  obtain ⟨n,hn⟩ := exists_nat_gt (-F X c t / (k*v))
  obtain ⟨Z,hZ,_,h⟩ := aux n
  linarith only [bad Z hZ,h,(div_lt_iff₀ (mul_pos hk hv)).mp hn]

/-- The starting family has mass and radius one. -/
def start : State := ⟨Unit,inferInstance,
  ⟨fun _ => 0, fun _ => 1, fun _ => 1, ⟨by simp, by simp⟩, by simp⟩⟩

theorem start_pos (hc : c < 2 * s) : 0 < F start c s := by
  have hv : start.V = 2 := exterior_unit
  have hw : weight start.family.b start.family.m = 1 := by simp [start,weight]
  have he : 0 ≤ energy start.family.x start.family.m 0 :=
    (div_nonneg (integral_nonneg fun z => start.family.entropy_nn (le_refl 0) z)
      (by positivity))
  rw [F,hv,hw]
  linarith only [hc,he]

/-- Convert positive excess to an actual violation on these same sites
with their true nearest spacings. -/
theorem violation (hc : 0 ≤ c) (hX : 0 < F X c 0) :
    ∃ (u : X.I → ℂ) (b : X.I → ℝ), mass u = X.family.m ∧ Nearest X.family.x b ∧
      c * W b u < |H X.family.x u| := by
  obtain ⟨u,hu,hm⟩ := phaseMaximum X.family.x X.family.m X.family.nn 0
  have he := (phaseIdentity X.family.x X.family.adm.injective u 0 le_rfl).2 hm
  simp only [phase, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero] at he
  rw [F,zero_mul,add_zero,← hu,he,sub_pos] at hX
  rcases subsingleton_or_nontrivial X.I with h | h
  · have hz : cForm X.family.x u = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact Finset.sum_eq_zero fun j _ => by simp [Subsingleton.elim j i]
    rw [H,hz,Complex.zero_re] at hX
    exact (hX.not_ge (mul_nonneg hc (W_nonneg X.family.adm u))).elim
  obtain ⟨b,hb,hle⟩ := admissible_exists_nearest X.family.adm
  refine ⟨u,b,hu,hb,lt_of_le_of_lt ?_ (hX.trans_le (le_abs_self _))⟩
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    div_le_div_of_nonneg_left (mass_nonneg u i) (X.family.adm.pos i) (hle i)) hc

end WeightedHilbert.Insertion

