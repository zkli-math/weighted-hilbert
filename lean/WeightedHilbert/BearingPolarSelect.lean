import WeightedHilbert.BearingPolarShape

/-!
# Erasing coefficients

Replace the coefficients outside the selected blocks by zero
and bound the squared weighted norm of the change. Selection
is unaffected by all subsequent changes of phase.
-/
noncomputable section
open Finset
open scoped Classical
namespace WeightedHilbert.Bearing.Polar
open Profile Strings

variable {n : ℕ} {x b : Fin n → ℝ} {u v : Fin n → ℂ} {a μ : ℝ}
    {B : Block b} {s : Finset (Block b)}

def cut (u : Fin n → ℂ) (s : Finset (Block b)) (j : Fin n) : ℂ :=
  if ∃ B ∈ s, ∃ i, B.site i = j then u j else 0

lemma cut_at (hB : B ∈ s) (u : Fin n → ℂ) (i : Fin B.len) :
    cut u s (B.site i) = u (B.site i) :=
  if_pos ⟨B,hB,i,rfl⟩

lemma cut_weight (hB : B ∈ s) (u : Fin n → ℂ) :
    B.weights (cut u s) = B.weights u := by
  funext i
  simp only [Block.weights,Profile.sizeOf,mass,cut_at hB]

lemma cut_support (u : Fin n → ℂ) {i : Fin n} (hi : cut u s i ≠ 0) :
    ∃ B ∈ s, ∃ j, B.site j = i :=
  of_not_not fun h => hi (if_neg h)

lemma cut_selected (x b : Fin n → ℝ) (u : Fin n → ℂ) :
    Selected x b (cut u (retained x b u)) (retained x b u) := by
  refine ⟨fun _ h => (mem_iff.mp h).1,?_,?_,fun _ => cut_support _⟩
  · intro B hB
    rw [weightB,cut_weight hB]
    exact (mem_iff.mp hB).2.1
  · intro B hB i
    rw [weightB,cut_weight hB]
    exact (mem_iff.mp hB).2.2 i

lemma same_weights (hm : mass v = mass u) (B : Block b) : B.weights v = B.weights u := by
  funext i
  simp only [Block.weights,Profile.sizeOf,hm]

lemma same_weight (hm : mass v = mass u) (B : Block b) : weightB v B = weightB u B := by
  rw [weightB,weightB,same_weights hm]

lemma same_norm (hm : mass v = mass u) (i : Fin n) : ‖v i‖ = ‖u i‖ := by
  have ht := congrFun hm i
  simp only [mass,Complex.normSq_eq_norm_sq] at ht
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ht

lemma same_selected (h : Selected x b u s) (hm : mass v = mass u) : Selected x b v s := by
  refine ⟨h.distortion,?_,?_,?_⟩
  · intro B hB
    rw [same_weight hm]
    exact h.positive B hB
  · intro B hB i
    rw [same_weight hm,same_weights hm]
    exact h.lower B hB i
  · intro j hj
    apply h.support j
    exact norm_ne_zero_iff.mp ((same_norm hm j) ▸ (norm_ne_zero_iff.mpr hj))

lemma covered {j : Fin n} (h : ActiveBlock b j) :
    j ∈ (univ.image (Block.embed (b := b))) := by
  obtain ⟨k,hk,l,r,_,_,hl,hr,he,ha,hb,hc⟩ := h
  let B : Block b := ⟨l,r,k,hk,he,ha,hb,hc⟩
  let i : Fin B.len := ⟨j.val-l.val,by change _ < k; omega⟩
  refine mem_image.mpr ⟨⟨B,i⟩,mem_univ _,Fin.ext ?_⟩
  change l.val + (j.val-l.val) = j.val
  omega

lemma cover_le (hp : ∀ i, 0 < b i) (u : Fin n → ℂ) :
    W b u ≤ outside b u + ∑ B : Block b, weightB u B := by
  let I := univ.image (Block.embed (b := b))
  have he : ∑ B : Block b, weightB u B = ∑ j ∈ I, Profile.sizeOf b u j := by
    unfold I
    rw [sum_image (Block.injective hp).injOn]
    exact Fintype.sum_sigma (fun p : Σ B : Block b, Fin B.len =>
      Profile.sizeOf b u (Block.embed p)) |>.symm
  have hf : univ.filter (fun j => j ∈ I) = I := by ext; simp
  rw [he,← hf]
  unfold W weight outside
  rw [sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases h : ActiveBlock b j
  · rw [if_pos h,if_pos (covered h),zero_add]
    exact le_rfl
  rw [if_neg h]
  apply le_add_of_nonneg_right
  split_ifs
  · exact size_nonneg hp u _
  exact le_rfl

lemma cut_diff (hp : ∀ i, 0 < b i) (u : Fin n → ℂ) (s : Finset (Block b)) (i : Fin n) :
    Profile.sizeOf b (cut u s - u) i ≤ Profile.sizeOf b u i := by
  rw [Profile.sizeOf,mass,Pi.sub_apply,cut]
  split_ifs
  · simpa using size_nonneg hp u i
  simp [Profile.sizeOf,mass]

lemma cut_outside (hp : ∀ i, 0 < b i) (u : Fin n → ℂ) (s : Finset (Block b)) :
    outside b (cut u s - u) ≤ outside b u := by
  unfold outside
  apply sum_le_sum
  intro i _
  split_ifs
  · exact le_rfl
  exact cut_diff hp u s i

namespace Setup
variable (h : Setup x b a μ)
include h

lemma cut_block (u : Fin n → ℂ) (B : Block b) :
    weightB (cut u (retained x b u) - u) B ≤ 10^6 * shapeB x u a B := by
  by_cases hB : B ∈ retained x b u
  · have he : weightB (cut u (retained x b u) - u) B = 0 := by
      simp [weightB,Block.weights,Profile.sizeOf,mass,cut_at hB]
    rw [he]
    exact mul_nonneg (by norm_num) (h.shape_nn _ _)
  exact (sum_le_sum (s := univ) fun i _ =>
    cut_diff h.nearest.pos u (retained x b u) (B.site i)).trans (h.discarded hB)

lemma cut_error (u : Fin n → ℂ) :
    W b (cut u (retained x b u) - u) ≤ 10^25 * defect x b u μ := by
  have hs := sum_le_sum (s := univ) fun B _ => h.cut_block u B
  rw [← mul_sum] at hs
  refine (cover_le h.nearest.pos _).trans
    ((add_le_add (cut_outside h.nearest.pos u _) hs).trans ?_)
  change outside b u + 10^6 * Profile.distance x b u a ≤ _
  linarith only [h.outside_le u,h.shape u,h.defect_nn u]

end Setup
end WeightedHilbert.Bearing.Polar
