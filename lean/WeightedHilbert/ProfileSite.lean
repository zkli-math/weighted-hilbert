import WeightedHilbert.ProfileIntegral

/-!
# One nonnegative error at each site

The open intervals between successive sites are disjoint. Assign their
integrals to the left endpoints and include the two other terms in the
integral budget. A site can be used at most twice within its string.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Profile
open Strings Stopping Gap

variable {n : ℕ} {x y b : Fin n → ℝ} {u : Fin n → ℂ} {i j : Fin n}
  {a μ : ℝ}

def interval (y : Fin n → ℝ) (i : Fin n) : Set ℝ :=
  if h : i.val+1 < n then Ioo (y i) (y ⟨i.val+1,h⟩) else ∅

theorem interval_eq (h : i.val+1 = j.val) :
    interval y i = Ioo (y i) (y j) := by
  have hl : i.val+1 < n := by omega
  rw [interval,dif_pos hl,show (⟨i.val+1,hl⟩ : Fin n) = j from Fin.ext h]

theorem separate (hy : StrictMono y) (h : i < j) :
    Disjoint (interval y i) (interval y j) := by
  have hi : i.val+1 < n := by omega
  rw [interval,dif_pos hi,interval]
  split
  · apply Set.disjoint_left.mpr
    intro z hz hz'
    exact (not_lt_of_ge (hy.monotone (show (⟨i.val+1,hi⟩ : Fin n) ≤ j by change i.val+1 ≤ j.val; omega)))
      (hz'.1.trans hz.2)
  · exact disjoint_empty _

variable (p : Plan x b u a)

def piece (i : Fin n) := ∫ z in interval p.y i, p.err z

theorem piece_nonneg (i : Fin n) : 0 ≤ piece p i :=
  integral_nonneg_of_ae (ae_restrict_of_ae p.err_nonneg)

theorem pieces : (∑ i, piece p i) ≤ ∫ z, p.err z := by
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin n)), MeasurableSet (interval p.y i) := by
    intro i _
    unfold interval
    split
    · exact measurableSet_Ioo
    · exact MeasurableSet.empty
  have hdis : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
      (Function.onFun Disjoint (interval p.y)) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact separate p.mono h
    · exact (separate p.mono h).symm
  unfold piece
  rw [← integral_biUnion_finset Finset.univ hmeas hdis (fun i _ => p.err_int.integrableOn)]
  exact setIntegral_le_integral p.err_int p.err_nonneg

def charge (i : Fin n) :=
  80000*piece p i +
    60000*((right x b i+left x b i)*sizeOf b u i) + p.cheap i

lemma charge_lower (hx : StrictMono x) (hb : Admissible x b) (i : Fin n) :
    80000*piece p i + 60000*right x b i*sizeOf b u i + p.cheap i ≤ charge p i := by
  unfold charge
  linarith only [mul_nonneg (left_range hx hb i).1 (size_nonneg hb.pos u i)]

lemma cheap_le (hx : StrictMono x) (hb : Admissible x b) (i : Fin n) :
    p.cheap i ≤ charge p i := by
  refine le_trans ?_ (charge_lower p hx hb i)
  have h := mul_nonneg (right_range hx hb i).1 (size_nonneg hb.pos u i)
  linarith only [piece_nonneg p i,h]

lemma charge_nonneg (hx : StrictMono x) (hb : Admissible x b) (i : Fin n) :
    0 ≤ charge p i := (p.cheap_nonneg i).trans (cheap_le p hx hb i)

lemma gap_le (hx : StrictMono x) (hb : Admissible x b) (i : Fin n) :
    right x b i*sizeOf b u i ≤ charge p i := by
  refine le_trans ?_ (charge_lower p hx hb i)
  have h := mul_nonneg (right_range hx hb i).1 (size_nonneg hb.pos u i)
  linarith only [piece_nonneg p i,h,p.cheap_nonneg i]

theorem charges (h : Crossing a μ) (hx : StrictMono x) (hb : Admissible x b) :
    (∑ i, charge p i) ≤ (4*10^11) * (μ * W b u - |H x u|) := by
  have h₁ : 0 ≤ ∫ z, p.err z := integral_nonneg_of_ae p.err_nonneg
  have h₂ := Finset.sum_nonneg (s := Finset.univ) fun i _ => p.cheap_nonneg i
  have h₃ := total_nonneg hx hb u
  have hs := p.integral_budget h hx hb
  have hn : 0 ≤ μ * W b u - |H x u| := by
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 2*Real.pi)
    linarith only [hs,h₁,h₂,h₃]
  have hπ : Real.pi ≤ 16/5 := by linarith only [Real.pi_lt_d20]
  have hu := mul_le_mul_of_nonneg_right hπ hn
  unfold charge
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  change 80000*(∑ i, piece p i) + 60000*total x b u + (∑ i, p.cheap i) ≤ _
  linarith only [hs,h₁,h₂,h₃,pieces p,hu,hn]

end WeightedHilbert.Profile
