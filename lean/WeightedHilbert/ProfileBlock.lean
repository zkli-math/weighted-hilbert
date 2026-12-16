import WeightedHilbert.ProfileSite
import WeightedHilbert.OptimalVector

/-!
# Summing over marked blocks

The two end tests force different marked blocks to be disjoint. The
offset of a site in a block is consequently independent of the procedure
that found it.
-/
noncomputable section
namespace WeightedHilbert.Profile
open Strings Gap Finset

variable {n : ℕ} {b : Fin n → ℝ}

structure Block (b : Fin n → ℝ) where
  first : Fin n
  last : Fin n
  len : ℕ
  active : len = 42 ∨ len = 43
  count : first.val + len = last.val + 1
  lower : ToLeft b first
  upper : ToRight b last
  inside : CloseInside b first last

namespace Block

lemma endpoints {R S : Block b} (hl : R.first = S.first) (hr : R.last = S.last) :
    R = S := by
  have hn : R.len = S.len := by have := R.count; have := S.count; omega
  cases R
  cases S
  simp_all

instance : Fintype (Block b) :=
  Fintype.ofInjective (fun R : Block b => (R.first,R.last))
    fun _ _ h => endpoints (congrArg Prod.fst h) (congrArg Prod.snd h)

variable (R : Block b)

lemma range : 33 ≤ R.len ∧ R.len ≤ 55 := by have := R.active; omega

def site (I : Fin R.len) : Fin n :=
  ⟨R.first.val+I.val,by have := R.count; omega⟩

@[simp] lemma val (I : Fin R.len) : (R.site I).val = R.first.val + I.val := rfl

theorem bounds (I : Fin R.len) : R.first ≤ R.site I ∧ R.site I ≤ R.last := by
  have := R.val I
  have := R.count
  omega

lemma step {I J : Fin R.len} (h : I.val+1 = J.val) :
    (R.site I).val+1 = (R.site J).val := by rw [val,val]; omega

lemma similar {I J : Fin R.len} (h : I.val+1 = J.val) :
    Similar (b (R.site I)) (b (R.site J)) :=
  R.inside _ _ (R.bounds I).1 (R.step h) (R.bounds J).2

lemma interior (I : Fin R.len) : InteriorLength b (R.site I) R.len :=
  ⟨R.first,R.last,R.range.1,R.range.2,(R.bounds I).1,(R.bounds I).2,
    R.count,R.lower,R.upper,R.inside⟩

theorem unique (hb : ∀ i, 0 < b i) (S : Block b) (I : Fin R.len)
    (h₁ : S.first ≤ R.site I) (h₂ : R.site I ≤ S.last) : R = S := by
  have h₃ := (R.bounds I).1.trans h₂
  have h₄ := h₁.trans (R.bounds I).2
  exact endpoints
    (le_antisymm (S.inside.left_boundary hb R.lower h₃) (R.inside.left_boundary hb S.lower h₄))
    (le_antisymm (R.inside.right_boundary hb S.upper h₃) (S.inside.right_boundary hb R.upper h₄))

lemma offset (hb : ∀ i, 0 < b i) {f : Fin R.len → Fin n} {s t : Fin R.len → ℝ}
    (pl : Placement b f 0 0 s t) (ca : Candidate R.len 0 0)
    (high : ∀ i j : Fin R.len, i.val+1 = j.val → η < min (s i) (t j))
    {I K : Fin R.len} (he : f K = R.site I) : K = I := by
  let z : Fin R.len := ⟨0,by have := R.active; omega⟩
  have hz : z.val = 0 := rfl
  obtain ⟨l,r,_,_,hl,hr,hc,ha,hd,hi⟩ := pl.interior hb ca high z
  have eq := le_antisymm hl (hi.left_boundary hb (pl.lower rfl z hz) hr)
  have ho := pl.offset z hz K
  rw [he,← eq] at ho
  let S : Block b := ⟨l,r,R.len,R.active,hc,ha,hd,hi⟩
  have hf : R.first = l := congrArg first (R.unique hb S I
    (show l ≤ R.site I by omega) (show R.site I ≤ r by omega))
  rw [val,hf] at ho
  exact Fin.ext (by omega)

def embed : (Σ R : Block b, Fin R.len) → Fin n := fun x => x.1.site x.2

lemma injective (hb : ∀ i, 0 < b i) : Function.Injective (embed (b := b)) := by
  rintro ⟨R,I⟩ ⟨S,J⟩ h
  change R.site I = S.site J at h
  have eq := R.unique hb S I (h.symm ▸ (S.bounds J).1) (h.symm ▸ (S.bounds J).2)
  subst S
  have he : I = J := Fin.ext (by have := R.val I; have := R.val J; omega)
  subst J
  rfl

theorem sum_le (hb : ∀ i, 0 < b i) {f : Fin n → ℝ} (h : ∀ i, 0 ≤ f i) :
    (∑ R : Block b, ∑ I, f (R.site I)) ≤ ∑ i, f i := by
  refine (Fintype.sum_sigma (fun x : Σ R : Block b, Fin R.len => f (embed x))).ge.trans ?_
  rw [← sum_image (f := f) (injective hb).injOn]
  exact sum_le_univ_sum_of_nonneg h

end Block
end WeightedHilbert.Profile
