import WeightedHilbert.ProfileBlock

/-!
# The local model on a marked interval

For two neighbors which both have the smaller allowance, the sum of
their masses suffices. Otherwise the construction has already furnished
the two rays from the proper positions in the unique model string.
-/
noncomputable section
namespace WeightedHilbert.Profile
open Strings Stopping Regular Gap
open scoped Classical

variable {n : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {a : ℝ}

lemma cheap_error {w v M N : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) (hm : 3 < M) (hn : 3 < N) :
    errorAt w v M N ≤ w+v := by
  have h₁ := div_nonneg hw (by linarith : 0 ≤ M)
  have h₂ := div_nonneg hv (by linarith : 0 ≤ N)
  have h₃ := div_le_self hw (by linarith : 1 ≤ M)
  have h₄ := div_le_self hv (by linarith : 1 ≤ N)
  unfold errorAt
  nlinarith only [Real.sq_sqrt h₁,Real.sq_sqrt h₂,h₃,h₄,
    mul_nonneg (Real.sqrt_nonneg (w/M)) (Real.sqrt_nonneg (v/N))]

variable (p : Plan x b u a)

lemma kept {i j : Fin n} (hx : StrictMono x) (hb : Admissible x b)
    (hi : i.val+1 = j.val)
    (hk : Keep (b i) (b j) (p.r i) (p.l i) (p.r j) (p.l j)) :
    ModelGap (Boundary.actual a) b a i (p.r i) (p.l i) (p.r j) (p.l j) ∧
    (∀ t ∈ zone, Tilt (forward p.y b i) (backward p.y b j) t (right x b i)) := by
  have hd : 0 < max (b i) (b j) := lt_max_of_lt_left (hb.pos i)
  have hu : η < min (forward p.z b i) (backward p.z b j) := by
    rw [forward_eq hi,backward_eq hi,p.closed _ _ hi,min_div_div_right hd.le,lt_div_iff₀ hd]
    exact hk.1
  refine ⟨(p.model i j hi hu).resolve_left hk.2,?_⟩
  obtain ⟨hp,hq,hδ⟩ := adjust_ratio hk.1 (hb.pos i) (hb.pos j)
    (Compression.max_le_gap hx hb (by omega))
  rw [forward_eq hi,backward_eq hi,p.middle _ _ hi,target,Gap.size,if_pos hk,right_eq hi]
  exact fun _ ht => ⟨hp,hq,ht,hδ⟩

namespace Block

variable (R : Block b) {I J : Fin R.len}

def model (a : ℝ) := mass (Mixture.vector R.len a)

lemma model_range (ha : TestPoint a) : MassRange (R.model a) :=
  fun i => Approx.range R.range.1 R.range.2 i
    (Q_masses R.range.1 R.range.2 ha (Mixture.solves' R.active ha) i)

lemma model_symmetry (ha : TestPoint a) : ∀ i, R.model a i.rev = R.model a i :=
  Q_symmetry R.range.1 R.range.2 ha (Mixture.solves' R.active ha)

lemma identify (ha : TestPoint a) (hb : ∀ i, 0 < b i) (hIJ : I.val+1 = J.val)
    (hg : ModelGap (Boundary.actual a) b a (R.site I)
      (p.r (R.site I)) (p.l (R.site I)) (p.r (R.site J)) (p.l (R.site J))) :
    p.r (R.site I) = ray (R.model a) (2 * Real.pi * a) I ∧
    p.l (R.site J) = ray (R.model a) (2 * Real.pi * a) J.rev := by
  obtain ⟨k,K,L,v,hkl,rows,⟨s,t,f,pl,ca,high,he⟩,hr⟩ := hg
  have hi := pl.interior hb ca high K
  rw [he] at hi
  have hlen := hi.unique hb (R.interior I)
  subst k
  have h₁ := R.offset hb pl ca high he
  subst K
  have h₂ : L = J := Fin.ext (by omega)
  subst L
  have hv := (Q_solve R.range.1 R.range.2 ha).unique rows.solution (Mixture.solves' R.active ha)
  subst v
  exact ⟨hr.1,hr.2.2.2⟩

lemma modest_le (hx : StrictMono x) (hb : Admissible x b) {i : Fin n}
    (hi : Modest (p.r i) (p.l i)) : sizeOf b u i ≤ charge p i := by
  have hc := cheap_le p hx hb i
  rw [Plan.cheap,if_pos hi] at hc
  exact hc

theorem neighbors (ha : TestPoint a) (hx : StrictMono x) (hb : Admissible x b)
    (hIJ : I.val+1 = J.val) :
    errorAt (sizeOf b u (R.site I)) (sizeOf b u (R.site J)) (R.model a I) (R.model a J) ≤
      charge p (R.site I) + charge p (R.site J) := by
  have hm := R.model_range ha
  by_cases h : Modest (p.r (R.site I)) (p.l (R.site I)) ∧
      Modest (p.r (R.site J)) (p.l (R.site J))
  · refine (cheap_error (size_nonneg hb.pos _ _) (size_nonneg hb.pos _ _)
      (hm I).1 (hm J).1).trans ?_
    exact add_le_add (modest_le p hx hb h.1) (modest_le p hx hb h.2)
  have hi := R.step hIJ
  obtain ⟨hg,ht⟩ := kept p hx hb hi ⟨R.similar hIJ,h⟩
  obtain ⟨h₁,h₂⟩ := R.identify p ha hb.pos hIJ hg
  have hh := integrated p hi R.range.2 hm (R.model_symmetry ha) hIJ h₁ h₂ ht
  refine hh.trans (le_add_of_le_of_nonneg ?_ (charge_nonneg p hx hb _))
  apply le_trans _ (charge_lower p hx hb _)
  rw [piece,interval_eq hi]
  exact le_add_of_nonneg_right (p.cheap_nonneg _)

end Block
end WeightedHilbert.Profile
