import WeightedHilbert.BearingInterGaps
import WeightedHilbert.RateTravelBlocks

/-!
# Distinct blocks and the effect of shortening

Every two marked blocks have an intervening site, whose coefficient
may vanish. Their occupied intervals have disjoint interiors. Distances
between first sites after shortening are compared to the original
distance between the two blocks.
-/
noncomputable section
namespace WeightedHilbert.Bearing.Inter
open Profile Strings Finset
open scoped Classical

variable {n : ℕ} {b x y : Fin n → ℝ} {A B : Block b} {u : Fin n → ℂ} {s : Finset (Block b)}

theorem first_injective (hb : ∀ i, 0 < b i) :
    Function.Injective (fun B : Block b => B.first) := by
  intro A B h
  change A.first = B.first at h
  exact A.unique hb B (start A) (by rw [site_start,h]) (by rw [site_start,h]; exact RateTravel.block_order B)

theorem order (hb : ∀ i, 0 < b i) (hne : A ≠ B) :
    A.last < B.first ∨ B.last < A.first := by
  by_contra! h
  apply hne
  rcases le_total B.first A.first with hi|hi
  · exact A.unique hb B (start A) (by rwa [site_start]) (by rw [site_start]; exact h.2)
  · exact (B.unique hb A (start B) (by rwa [site_start]) (by rw [site_start]; exact h.1)).symm

lemma apart_of_order (hx : StrictMono x) (hb : Admissible x b) (h : A.last < B.first) :
    (row x A).right ≤ (row x B).left := by
  obtain ⟨j,hj,hj'⟩ := A.upper
  obtain ⟨i,hi,hi'⟩ := B.lower
  have h₁ : A.last < j := by omega
  have h₂ : j < B.first := by
    by_contra! hle
    have h₃ : j = B.first := Fin.ext (by omega)
    have h₄ : i = A.last := Fin.ext (by omega)
    rw [h₃] at hj'
    rw [h₄] at hi'
    exact (hj'.trans (mul_lt_of_lt_one_left (hb.pos _) sigma_lt_one)).not_ge
      (hi'.trans (mul_lt_of_lt_one_left (hb.pos _) sigma_lt_one)).le
  have ha := (radius_last A).trans ((le_max_left _ _).trans (Compression.max_le_gap hx hb h₁))
  have hb' := (radius_first B).trans ((le_max_right _ _).trans (Compression.max_le_gap hx hb h₂))
  dsimp only [row]
  linarith only [ha,hb']

theorem layout (hx : StrictMono x) (hb : Admissible x b) (hs : Selected x b u s) :
    Layout x b s := by
  refine ⟨fun B hB => sound hx hb (hs.distortion B hB),
    fun B hB => spacing_range hx hb (hs.distortion B hB),?_⟩
  intro A _ B _ hne
  exact (order hb.pos hne).imp (apart_of_order hx hb) (apart_of_order hx hb)

theorem contracted (hx : StrictMono x) (hb : Admissible x b)
    (hy : StrictMono y) (hc : ClosedGaps n y b) (i j : Fin n) :
    |y i-y j| ≤ |x i-x j| := by
  have hm : Monotone (fun k => x k-y k) := by
    cases n with
    | zero => exact fun k => k.elim0
    | succ k =>
      apply Fin.monotone_iff_le_succ.mpr
      intro t
      have ht := Compression.max_le_gap hx hb (Fin.castSucc_lt_succ t)
      rw [← hc _ _ (show t.castSucc.val+1 = t.succ.val from rfl)] at ht
      linarith only [ht]
  rcases le_total i j with h|h
  · rw [abs_sub_comm (y i),abs_sub_comm (x i),abs_of_nonneg (sub_nonneg.mpr (hy.monotone h)),
      abs_of_nonneg (sub_nonneg.mpr (hx.monotone h))]
    linarith only [hm h]
  · rw [abs_of_nonneg (sub_nonneg.mpr (hy.monotone h)),abs_of_nonneg (sub_nonneg.mpr (hx.monotone h))]
    linarith only [hm h]

lemma diameter (hA : Sound (row x A)) : x A.last - x A.first ≤ 43 * radius A := by
  have hp : 0 < radius A := hA.hp
  have herr : errB x A ≤ 1/10^6 := hA.small
  have hk : (A.len : ℝ) ≤ 43 := by
    exact_mod_cast (show A.len ≤ 43 by have := A.active; omega)
  have he := (abs_le.mp hA.extent).2
  dsimp only [row] at he
  linarith only [he,hp,mul_le_mul_of_nonneg_right herr hp.le,mul_le_mul_of_nonneg_right hk hp.le]

lemma dist_comm (x : Fin n → ℝ) (A B : Block b) : dist (row x A) (row x B) =
    dist (row x B) (row x A) := by rw [dist,dist,add_comm (row x A).h,max_comm]

lemma dist_ge (hb : ∀ i, 0 < b i) (h : apart (row x A) (row x B)) :
    0 < dist (row x A) (row x B) ∧
    radius A + radius B ≤ dist (row x A) (row x B) := by
  have hm : 0 ≤ max ((row x A).left - (row x B).right) ((row x B).left - (row x A).right) := by
    rcases h with h|h
    · exact (sub_nonneg.mpr h).trans (le_max_right _ _)
    · exact (sub_nonneg.mpr h).trans (le_max_left _ _)
  exact ⟨add_pos_of_pos_of_nonneg (add_pos (radius_pos hb A) (radius_pos hb B)) hm,
    le_add_of_nonneg_right hm⟩

theorem first_dist (hx : StrictMono x) (hb : Admissible x b) (hy : StrictMono y)
    (hc : ClosedGaps n y b) (hA : Sound (row x A)) (hB : Sound (row x B))
    (h : apart (row x A) (row x B)) :
    |y A.first-y B.first| ≤ 44 * dist (row x A) (row x B) := by
  have hd := (dist_ge hb.pos h).2
  have h₁ : x A.first-x B.last ≤ dist (row x A) (row x B) := by
    rw [dist]
    dsimp only [row]
    linarith only [le_max_left (x A.first-radius A-(x B.last+radius B))
      (x B.first-radius B-(x A.last+radius A))]
  have h₂ : x B.first-x A.last ≤ dist (row x A) (row x B) := by
    rw [dist]
    dsimp only [row]
    linarith only [le_max_right (x A.first-radius A-(x B.last+radius B))
      (x B.first-radius B-(x A.last+radius A))]
  exact (contracted hx hb hy hc _ _).trans (abs_le.mpr
    ⟨by linarith only [hd,h₂,diameter hA,radius_pos hb.pos B],
     by linarith only [hd,h₁,diameter hB,radius_pos hb.pos A]⟩)

end WeightedHilbert.Bearing.Inter
