import WeightedHilbert.BearingCis
/-!
# Visiting just the retained sites

The positions of all sites, including the ones with vanishing mass, are
kept when taking nearest spacings. The stopping probabilities themselves
are only needed on the union of the selected rows.
-/
noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace WeightedHilbert.Bearing
open Profile

variable {n : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {s : Finset (Block b)} {a μ : ℝ}

def sites (s : Finset (Block b)) : Finset (Σ B : Block b, Fin B.len) :=
  s.sigma fun _ => univ

theorem retained_sum (hb : ∀ i, 0 < b i) (sel : Selected x b u s)
    (f : Fin n → ℝ) (hf : ∀ i, u i = 0 → f i = 0) :
    (∑ B ∈ s, ∑ i, f (B.site i)) = ∑ i, f i := by
  rw [sum_sigma' s (fun B => (univ : Finset (Fin B.len))) (fun B i => f (B.site i))]
  change (∑ k ∈ sites s, f (Block.embed k)) = _
  rw [← sum_image (f := f) (Block.injective hb).injOn]
  refine sum_subset (subset_univ _) fun i _ hi => hf i ?_
  by_contra hu
  obtain ⟨B,hB,j,rfl⟩ := sel.support i hu
  exact hi (mem_image.mpr ⟨⟨B,j⟩,mem_sigma.mpr ⟨hB,mem_univ _⟩,rfl⟩)

theorem positive_exp (hc : Crossing a μ) (hb : ∀ i, 0 < b i) (x : Fin n → ℝ)
    (B : Block b) (i : Fin B.len) {z : ℝ} (hz : z ≠ x (B.site i)) :
    0 < (row x B).expn a i z := by
  have hr : 0 < radius B := (lt_inf'_iff _).mpr fun _ _ => hb _
  simp only [Row.expn,Stopping.exponent,Stopping.k,Stopping.ell,Regular.ray,
    row,div_one,sub_self,zero_mul,sub_zero]
  split
  · rename_i h
    exact Regular.K_pos (profile_pos hc B.active) _ (div_pos (sub_pos.mpr h) hr)
  · rename_i h
    have hg := lt_of_le_of_ne (le_of_not_gt h) hz
    rw [if_pos hg]
    exact Regular.K_pos (profile_pos hc B.active) _ (div_pos (sub_pos.mpr hg) hr)

theorem bill_probability (hc : Crossing a μ) (hx : StrictMono x) (hb : ∀ i, 0 < b i)
    (s : Finset (Block b)) :
    ∀ᵐ z : ℝ, (∑ B ∈ s, ∑ i, Real.exp (-bill x s B a i z)) ≤ 1 := by
  filter_upwards [Stopping.ae_distinct hx.injective] with z hz
  let d := fun k : Σ B : Block b, Fin B.len => |z - x (Block.embed k)|
  let e := fun k : Σ B : Block b, Fin B.len => (row x k.1).expn a k.2 z
  have hd : Function.Injective d := hz.1.comp (Block.injective hb)
  have he : ∀ k, 0 < e k := fun k => positive_exp hc hb x k.1 k.2 (hz.2 _)
  have hp := Stopping.total_probability (sites s) d e hd he
  refine le_trans ?_ ((le_add_of_nonneg_right (Real.exp_pos _).le).trans hp.le)
  unfold sites
  rw [sum_sigma]
  refine le_of_eq (sum_congr rfl fun B hB => sum_congr rfl fun i _ => ?_)
  have hc' : bill x s B a i z = Stopping.charge (sites s) d e ⟨B,i⟩ := by
    rw [bill,Row.own,show (row x B).x i = x (B.site i) from rfl,add_assoc,add_sum_erase s
      (fun A => (row x A).passes a (x (B.site i)) z) hB,Stopping.charge,sites,sum_sigma]
    rfl
  exact congrArg (fun t : ℝ => Real.exp (-t)) hc'

end WeightedHilbert.Bearing
