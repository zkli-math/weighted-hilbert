import WeightedHilbert.ProfileNeighbors
import WeightedHilbert.RateTravelDef
import WeightedHilbert.RateEntropy

/-!
# Passing probabilities on the compressed list

Use the budget of Section 10 on the fully closed list. There are
then no changes of location in this step. The only two types of
terms paid separately are sites outside the marked blocks and
the sites for which the cheaper of the two bounds was used.
-/
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace WeightedHilbert.Rate
open Strings Stopping Regular Gap
variable {n m : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {a μ : ℝ} {f : Tab.Data.Files}

theorem closed_plan (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (ha : TestPoint a) (hn : 1 ≤ n) (hx : StrictMono x) (hb : Nearest x b)
    (hc : ClosedGaps n x b) (u : Fin n → ℂ) : ∃ p : Plan x b u a, p.y = x := by
  have hs := ratios hx hb hc
  have hg : Ratios 2 2 (forward x b) (backward x b) :=
    ⟨hs.right,hs.left,hs.site,hs.edge,fun _ _ h => absurd h (by unfold Strings.Small; decide),
      fun _ _ h => absurd h (by unfold Strings.Small; decide)⟩
  obtain ⟨r,l,h,hl,hp⟩ := local_bound ha hb.pos (fun _ => models_of_checks ha hr ht)
    (Tab.Data.sound ht ha).2.2 n hn 2 2 _ _ id hg (full_placement hc)
  have hm : Partial x b x r l := by
    intro i j hij
    unfold target
    rw [hc i j hij]
    exact le_antisymm (size_range le_rfl).1 (size_range le_rfl).2
  exact ⟨⟨x,x,r,l,hx,hb,hc,hm,le_rfl,hp,
    tests hx hb.toAdmissible hc hm (Boundary.M₂_nonneg ha) h hp,
    fun i => budget_rate hx hb.toAdmissible ha i (h.budget i) (hl i)⟩,rfl⟩

def loss (μ : ℝ) (x b : Fin n → ℝ) (u : Fin n → ℂ) :=
  μ * W b u - energy x (mass u) 0

variable (p : Plan x b u a)

lemma cheap_budget (h : Crossing a μ) (hx : StrictMono x) (hb : Admissible x b) :
    (∫ z, p.err z) + (1/10^7)*(∑ i, p.cheap i) ≤ 2*Real.pi*loss μ x b u := by
  have hm := sum_le_sum (s := univ) fun i _ => p.small_cost h hx hb i
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hm
  have hg := total_nonneg hx hb u
  rw [p.err_sum,loss,W,weight]
  unfold Gap.total at hg
  linarith only [hm,hg,mul_le_mul_of_nonneg_left p.move Real.pi_pos.le]

include p in
lemma outside_budget (h : Crossing a μ) (hx : StrictMono x) (hb : Admissible x b) :
    (μ-tabLevel)/2 * outside b u ≤ loss μ x b u := by
  have he (i : Fin n) : (∫ z, p.X i z) ≤
      2 * Real.pi * rate x b a i * (mass u i / b i) := by
    have hm := div_nonneg (mass_nonneg u i) (p.spaced.pos i).le
    have hcost := (site_bound p.mono p.spaced.toAdmissible p.use i).trans (p.prices i)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcost hm)
    have hfun : p.X i = fun z => mass u i * (p.cost i z / (z-p.y i)^2) := by
      funext z; unfold Plan.X pole; ring
    change _ ≤ (b i * (∫ z, p.cost i z / (z-p.y i)^2)) * (mass u i / b i)
    rw [hfun,integral_const_mul]
    exact le_of_eq (by have := p.spaced.pos i; field_simp)
  have hm := sum_le_sum (s := univ) fun i _ => he i
  simp_rw [mul_assoc (2*Real.pi)] at hm
  rw [← mul_sum,price_total h] at hm
  have hg : 0 ≤ ∫ z, p.err z := integral_nonneg_of_ae p.err_nonneg
  rw [p.err_sum] at hg
  rw [loss]
  apply (mul_le_mul_iff_right₀ Real.pi_pos).mp
  linarith only [hm,hg,total_nonneg hx hb u,mul_le_mul_of_nonneg_left p.move Real.pi_pos.le]

def omitted (p : Plan x b u a) (i : Fin n) : ℝ :=
   (if ActiveBlock b i then 0 else Profile.sizeOf b u i) + p.cheap i

theorem omitted_nn (i : Fin n) : 0 ≤ omitted p i := by
  apply add_nonneg _ (p.cheap_nonneg i)
  split <;> [exact le_rfl;exact Profile.size_nonneg p.spaced.pos _ _]

theorem loss_bounds (h : Crossing a μ) (hx : StrictMono x) (hb : Admissible x b) :
    (∫ z, p.err z) + ∑ i, omitted p i ≤ 10^9 * loss μ x b u := by
  have hy := cheap_budget p h hx hb
  have ho := outside_budget p h hx hb
  have hm : 0 ≤ ∑ i, p.cheap i := sum_nonneg (fun i _ => p.cheap_nonneg i)
  have he : 0 ≤ ∫ z, p.err z := integral_nonneg_of_ae p.err_nonneg
  have hp : 0 ≤ loss μ x b u := by
    apply (mul_le_mul_iff_right₀ (show (0:ℝ)<2*Real.pi by positivity)).mp
    rw [mul_zero]
    linarith only [hy,hm,he]
  have hd : (49:ℝ)/10^9 ≤ μ-tabLevel := by
    have hc := h.digits.1
    norm_num [Pencil.L] at hc
    unfold tabLevel
    linarith
  have hw : 0 ≤ outside b u := sum_nonneg (fun i _ => by
    split <;> [exact le_rfl; exact div_nonneg (mass_nonneg _ _) (hb.pos i).le])
  unfold omitted Profile.sizeOf
  rw [sum_add_distrib]
  change _ + (outside b u + _) ≤ _
  linarith only [hy,ho,he,hp,mul_le_mul_of_nonneg_right hd hw,
      mul_le_mul_of_nonneg_right Real.pi_lt_four.le hp]

end WeightedHilbert.Rate
