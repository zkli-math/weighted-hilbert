import WeightedHilbert.RateBase

/-!
# A finite exterior subdivision for the quantitative insertion

At each site put marks at integer multiples of its radius, out to M radii
in either direction. Every consecutive pair of marks containing an exterior
point has open interior in the exterior. The number of these intervals is
bounded by the number of marks, irrespective of the ratio of the radii.
-/
noncomputable section
namespace WeightedHilbert.Rate.Insert
open Insertion Set

def marks (X : State) (M : ℕ) : Finset ℝ :=
  let P := (Finset.univ : Finset X.I) ×ˢ Finset.range (M+1)
  P.image (fun p => X.family.x p.1 + (p.2 : ℝ)*X.family.b p.1) ∪
    P.image (fun p => X.family.x p.1 - (p.2 : ℝ)*X.family.b p.1)

variable {X : State} {M : ℕ}

lemma marks_card (X : State) (M : ℕ) :
    (marks X M).card ≤ Fintype.card X.I * (M+1) + Fintype.card X.I * (M+1) := by
  unfold marks
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  all_goals
    apply Finset.card_image_le.trans
    rw [Finset.card_product, Finset.card_univ, Finset.card_range]

lemma marks_plus (i : X.I) {k : ℕ} (hk : k ≤ M) :
    X.family.x i + (k:ℝ) * X.family.b i ∈ marks X M := by
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨(i,k), Finset.mem_product.mpr
    ⟨Finset.mem_univ _, Finset.mem_range.mpr (by omega)⟩, rfl⟩

lemma marks_minus (i : X.I) {k : ℕ} (hk : k ≤ M) :
    X.family.x i - (k:ℝ) * X.family.b i ∈ marks X M := by
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨(i,k), Finset.mem_product.mpr
    ⟨Finset.mem_univ _, Finset.mem_range.mpr (by omega)⟩, rfl⟩

/-- Adjacent marks with open interval entirely in the exterior. -/
def intervals (X : State) (M : ℕ) : Finset (ℝ × ℝ) := by
  classical
  exact ((marks X M) ×ˢ (marks X M)).filter fun p =>
    p.1 < p.2 ∧ (∀ c ∈ marks X M, c ∉ Ioo p.1 p.2) ∧
      Ioo p.1 p.2 ⊆ (occupied X.family.x X.family.b)ᶜ

abbrev Piece (X : State) (M : ℕ) := ↥(intervals X M)

namespace Piece

def left (s : Piece X M) : ℝ := s.val.1
def right (s : Piece X M) : ℝ := s.val.2
def len (s : Piece X M) : ℝ := s.right - s.left
def midpoint (s : Piece X M) : ℝ := (s.left + s.right)/2
def interior (s : Piece X M) : Set ℝ := Ioo s.left s.right

lemma facts (s : Piece X M) :
    (s.left ∈ marks X M ∧ s.right ∈ marks X M) ∧ s.left < s.right ∧
    (∀ c ∈ marks X M, c ∉ s.interior) ∧
      s.interior ⊆ (occupied X.family.x X.family.b)ᶜ := by
  classical
  have h : s.val ∈ intervals X M := s.property
  unfold intervals at h
  rw [Finset.mem_filter, Finset.mem_product] at h
  exact h

lemma len_pos (s : Piece X M) : 0 < s.len := sub_pos.mpr s.facts.2.1

lemma outside (s : Piece X M) : s.interior ⊆ (occupied X.family.x X.family.b)ᶜ :=
  s.facts.2.2.2

lemma midpoint_mem (s : Piece X M) : s.midpoint ∈ s.interior := by
  have h := s.facts.2.1
  unfold interior midpoint
  exact ⟨by linarith, by linarith⟩

lemma restrict {s : Piece X M} {u v z : ℝ} (hu : u ∈ marks X M) (hv : v ∈ marks X M)
    (hz : z ∈ s.interior) (huv : z ∈ Ioo u v) : u ≤ s.left ∧ s.right ≤ v := by
  exact ⟨le_of_not_gt (fun h => s.facts.2.2.1 _ hu ⟨h,huv.1.trans hz.2⟩),
    le_of_not_gt (fun h => s.facts.2.2.1 _ hv ⟨hz.1.trans huv.2,h⟩)⟩

lemma disjoint {s t : Piece X M} (h : s ≠ t) : Disjoint s.interior t.interior := by
  refine disjoint_left.mpr fun z hs ht => h ?_
  have h₁ := restrict t.facts.1.1 t.facts.1.2 hs ht
  have h₂ := restrict s.facts.1.1 s.facts.1.2 ht hs
  exact Subtype.ext (Prod.ext (le_antisymm h₂.1 h₁.1) (le_antisymm h₁.2 h₂.2))

lemma left_injective : Function.Injective (left (X := X) (M := M)) := by
  intro s t h
  apply Subtype.ext
  refine Prod.ext h ?_
  change s.right = t.right
  apply le_antisymm
  · exact le_of_not_gt fun e => s.facts.2.2.1 _ t.facts.1.2 ⟨h ▸ t.facts.2.1,e⟩
  · exact le_of_not_gt fun e => t.facts.2.2.1 _ s.facts.1.2 ⟨h ▸ s.facts.2.1,e⟩

lemma card (X : State) (M : ℕ) : Fintype.card (Piece X M) ≤ (marks X M).card := by
  let f : Piece X M → ↥(marks X M) := fun s => ⟨s.left,s.facts.1.1⟩
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective f (fun _ _ h => left_injective (congrArg Subtype.val h))

end Piece

lemma has_piece (hM : 1 ≤ M) {z : ℝ} (hz : z ∉ marks X M)
    (ho : z ∉ occupied X.family.x X.family.b)
    {u v : ℝ} (hu : u ∈ marks X M) (hv : v ∈ marks X M) (huv : z ∈ Ioo u v) :
    ∃ s : Piece X M, z ∈ s.interior := by
  classical
  let L := (marks X M).filter (· < z)
  let U := (marks X M).filter (z < ·)
  have hL : L.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨hu,huv.1⟩⟩
  have hU : U.Nonempty := ⟨v,Finset.mem_filter.mpr ⟨hv,huv.2⟩⟩
  let a := L.max' hL
  let b := U.min' hU
  obtain ⟨ha,haz⟩ := Finset.mem_filter.mp (L.max'_mem hL)
  obtain ⟨hb,hzb⟩ := Finset.mem_filter.mp (U.min'_mem hU)
  have hno : ∀ c ∈ marks X M, c ∉ Ioo a b := by
    intro c hc hc'
    rcases lt_trichotomy c z with h|h|h
    · exact hc'.1.not_ge (L.le_max' c (Finset.mem_filter.mpr ⟨hc,h⟩))
    · exact hz (h ▸ hc)
    · exact hc'.2.not_ge (U.min'_le c (Finset.mem_filter.mpr ⟨hc,h⟩))
  have ho' : Ioo a b ⊆ (occupied X.family.x X.family.b)ᶜ := by
    rintro y hy ⟨i,hi⟩
    obtain ⟨hl,hr⟩ := abs_lt.mp hi
    rcases outside_own_interval _ _ i ho with h|h
    · have hm : X.family.x i - X.family.b i ∈ marks X M := by
        simpa using marks_minus i hM
      apply hno _ hm
      exact ⟨lt_of_lt_of_le haz h,lt_of_lt_of_le (by linarith) hy.2.le⟩
    · have hm : X.family.x i + X.family.b i ∈ marks X M := by
        simpa using marks_plus i hM
      apply hno _ hm
      exact ⟨lt_of_le_of_lt hy.1.le (by linarith),lt_of_le_of_lt h hzb⟩
  have hi : (a,b) ∈ intervals X M := by
    rw [intervals, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha,hb⟩,haz.trans hzb,hno,ho'⟩
  exact ⟨⟨(a,b),hi⟩,haz,hzb⟩

/-- A pole which is not in its tail forces its containing interval to
be at most one of its own radii long. -/
lemma bracket (i : X.I) {z : ℝ} (hz : z ∉ marks X M)
    (hf : |z-X.family.x i| < (M:ℝ) * X.family.b i) :
    ∃ u ∈ marks X M, ∃ v ∈ marks X M, z ∈ Ioo u v ∧ v-u = X.family.b i := by
  let d := |z-X.family.x i| / X.family.b i
  let k := ⌊d⌋₊
  have hb := X.family.adm.pos i
  have hd : 0 ≤ d := div_nonneg (abs_nonneg _) hb.le
  have hk : (k:ℝ) ≤ d := Nat.floor_le hd
  have h₁ : (k:ℝ) * X.family.b i ≤ |z-X.family.x i| := (le_div_iff₀ hb).mp hk
  have h₂ : |z-X.family.x i| < ((k:ℝ)+1) * X.family.b i :=
    (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one d)
  have hkm : k < M := by exact_mod_cast hk.trans_lt ((div_lt_iff₀ hb).mpr hf)
  rcases le_total (X.family.x i) z with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h₁ h₂
    have hdup : z ≠ X.family.x i + (k:ℝ) * X.family.b i :=
      fun he => hz (he.symm ▸ marks_plus i hkm.le)
    refine ⟨_,marks_plus i hkm.le,_,marks_plus i (Nat.succ_le_of_lt hkm),?_,?_⟩
    · refine ⟨lt_of_le_of_ne (by linarith) hdup.symm, ?_⟩
      push_cast
      linarith
    · push_cast
      ring
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at h₁ h₂
    have hdup : z ≠ X.family.x i - (k:ℝ) * X.family.b i :=
      fun he => hz (he.symm ▸ marks_minus i hkm.le)
    refine ⟨_,marks_minus i (Nat.succ_le_of_lt hkm),_,marks_minus i hkm.le,?_,?_⟩
    · refine ⟨?_, lt_of_le_of_ne (by linarith) hdup⟩
      push_cast
      linarith
    · push_cast
      ring

end WeightedHilbert.Rate.Insert
