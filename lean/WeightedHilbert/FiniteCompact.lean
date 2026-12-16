import WeightedHilbert.FiniteReach

/-!
# Attainment on passing the previous optimum

Use the compact region of the preceding lemma. In this region all
denominators that occur off the diagonal are bounded away from zero.
-/
noncomputable section
open Finset ComplexConjugate
open scoped Classical
namespace WeightedHilbert.FixedSize
open Rate
variable {n m : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {δ : ℝ}

abbrev Data (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℂ)

def regionBox (n : ℕ) (δ : ℝ) : Set (Data n) :=
  Set.Icc (fun _ => -((n:ℝ)/δ)) (fun _ => (n:ℝ)/δ) ×ˢ
    (Set.Icc (fun _ => (δ^2)^n) (fun _ => 1) ×ˢ Metric.closedBall 0 1)

def compactPart (n : ℕ) (δ : ℝ) : Set (Data n) :=
  regionBox n δ ∩ {z | (∀ i j, i ≠ j → z.2.1 i ≤ |z.1 i - z.1 j|) ∧
    (∑ i, ‖z.2.2 i‖^2 / max (z.2.1 i) ((δ^2)^n)) = 1}

lemma validPart {z : Data n} (hδ : 0 < δ) (hz : z ∈ compactPart n δ) :
    Admissible z.1 z.2.1 ∧ W z.2.1 z.2.2 = 1 := by
  have hl (i : Fin n) : (δ^2)^n ≤ z.2.1 i := hz.1.2.1.1 i
  refine ⟨⟨fun i => lt_of_lt_of_le (by positivity) (hl i),hz.2.1⟩,?_⟩
  have hw := hz.2.2
  simp only [max_eq_left (hl _)] at hw
  simpa only [W,weight,mass,Complex.normSq_eq_norm_sq] using hw

lemma compact (n : ℕ) (hδ : 0 < δ) : IsCompact (compactPart n δ) := by
  have h : IsCompact (regionBox n δ) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  apply h.inter_right
  rw [Set.setOf_and]
  refine IsClosed.inter ?_ (isClosed_eq ?_ continuous_const)
  · simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    apply isClosed_iInter
    intro _
    exact isClosed_le (by fun_prop) (by fun_prop)
  apply continuous_finset_sum
  intro i _
  apply Continuous.div (by fun_prop) (by fun_prop)
  exact fun z => ne_of_gt (lt_of_lt_of_le (by positivity) (le_max_right _ _))

def score (z : Data n) := ‖hilbertSum z.1 z.2.2‖

lemma continuous_score (n : ℕ) (hδ : 0 < δ) :
    ContinuousOn score (compactPart n δ) := by
  apply ContinuousOn.norm
  unfold hilbertSum
  apply continuousOn_finset_sum
  intro i _
  apply continuousOn_finset_sum
  intro j _
  by_cases hij : i = j
  · subst j; simp; exact continuousOn_const
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro z hz
  exact_mod_cast sub_ne_zero.mpr ((validPart hδ hz).1.injective.ne hij)

lemma near_choice (hn : 2 ≤ n) (hδ : 0 < δ) (hδ' : δ ≤ 1) {r : ℝ}
    (hr : r ∈ ratiosOf n) (he : finiteConstant (n-1) + 2*n^2*δ < r) :
    ∃ z ∈ compactPart n δ, score z = r := by
  obtain ⟨x,b,u,hx,hb,hu,rfl⟩ := hr
  obtain ⟨y,d,v,h,hv⟩ := normalize hb.toAdmissible hu (by omega)
  have hs := reach h hn hδ hδ' (by rwa [h.wt,mul_one,hv]) n
  have hfull : region y d δ n = univ := hs.resolve_right
      (not_lt.mpr (by simpa using card_le_univ (region y d δ n)))
  have hi (i : Fin n) : (δ^2)^n ≤ d i ∧ δ*|y i| ≤ n :=
    (mem_filter.mp (show i ∈ region y d δ n by rw [hfull]; exact mem_univ _)).2
  refine ⟨(y,d,v),⟨?_,h.adm.sep,?_⟩,hv⟩
  · have hy (i : Fin n) : -((n:ℝ)/δ) ≤ y i ∧ y i ≤ (n:ℝ)/δ := by
      rw [← abs_le,le_div_iff₀ hδ,mul_comm]
      exact (hi i).2
    refine ⟨⟨fun i => (hy i).1,fun i => (hy i).2⟩,
      ⟨fun i => (hi i).1,h.cap⟩,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr h.radius
  · simpa only [max_eq_left (hi _).1,W,weight,mass,Complex.normSq_eq_norm_sq] using h.wt

lemma attained_of_gap (hn : 2 ≤ n) (h : finiteConstant (n-1) < finiteConstant n) :
    finiteConstant n ∈ ratiosOf n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let δ := min 1 ((finiteConstant n - finiteConstant (n-1))/(4*n^2))
  have hp := sub_pos.mpr h
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := min_le_left _ _
  have he : finiteConstant (n-1) + 2*n^2*δ < finiteConstant n := by
    have ht : δ ≤ (finiteConstant n - finiteConstant (n-1))/(4*n^2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at ht
    linarith only [ht,h]
  obtain ⟨r,hr,hr'⟩ := exists_lt_of_lt_csSup (nonempty_ratios hn) he
  obtain ⟨z,hz,hz'⟩ := near_choice hn hδ hδ' hr hr'
  obtain ⟨w,hw,hm⟩ := (compact n hδ).exists_isMaxOn ⟨z,hz⟩ (continuous_score n hδ)
  have h₁ : finiteConstant n ≤ score w := by
    apply csSup_le (nonempty_ratios hn)
    intro s hs
    rcases le_or_gt s r with hsr|hsr
    · exact hsr.trans (hz' ▸ hm hz)
    obtain ⟨y,hy,hy'⟩ := near_choice hn hδ hδ' hs (hr'.trans hsr)
    rw [← hy']; exact hm hy
  obtain ⟨hb,hu⟩ := validPart hδ hw
  obtain ⟨q,hq,hq'⟩ := padded hb (u := w.2.2) (by rw [hu]; norm_num) hn (by simp)
  rw [hu,div_one] at hq'
  have h₂ := le_csSup (bounded_ratios n) hq
  have h₃ : finiteConstant n = q := le_antisymm (h₁.trans hq') h₂
  exact h₃.symm ▸ hq

end WeightedHilbert.FixedSize
