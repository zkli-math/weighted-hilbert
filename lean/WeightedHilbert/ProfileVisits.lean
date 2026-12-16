import WeightedHilbert.ProfileNearby

/-!
# The first two visits

When i and j are visited first, the two stopping probabilities depend on
only two exponents. On the unit string the latter have particularly simple
formulas even if they are evaluated at slightly different arguments.
-/
noncomputable section
open Set Finset
namespace WeightedHilbert.Profile
open Strings Stopping Regular

variable {n : ℕ} {i j : Fin n} {m d c x b : Fin n → ℝ} {s z : ℝ}

structure FirstTwo (d : Fin n → ℝ) (i j : Fin n) : Prop where
  lt : d i < d j
  later : ∀ k, k ≠ i → k ≠ j → d j < d k

namespace FirstTwo
variable (h : FirstTwo d i j)
include h

lemma best (k : Fin n) (hne : k ≠ i) : d i < d k := by
  rcases eq_or_ne k j with rfl|hk
  · exact h.lt
  · exact h.lt.trans (h.later k hne hk)

lemma ne : i ≠ j := fun he => h.lt.ne (congrArg d he)

lemma first (c : Fin n → ℝ) : charge univ d c i = F (c i) := by
  unfold charge
  rw [sum_eq_zero,add_zero]
  intro k _
  refine if_neg ?_
  rcases eq_or_ne k i with rfl|hk
  · exact lt_irrefl _
  · exact (h.best k hk).not_gt

lemma second (c : Fin n → ℝ) : charge univ d c j = F (c j) + c i := by
  unfold charge
  rw [sum_eq_single_of_mem i (mem_univ i),if_pos h.lt]
  intro k _ hk
  refine if_neg ?_
  rcases eq_or_ne k j with rfl|hk'
  · exact lt_irrefl _
  · exact (h.later k hk hk').not_gt

lemma sum_later (c : Fin n → ℝ) :
    Regular.later univ d c i = ∑ k ∈ univ.erase i, c k := by
  rw [Regular.later,← add_sum_erase _ _ (mem_univ i),if_neg (lt_irrefl _),zero_add]
  exact sum_congr rfl fun k hk => if_pos (h.best k (mem_erase.mp hk).1)

lemma sum_except (c : Fin n → ℝ) :
    c j + Regular.later univ d c j = ∑ k ∈ univ.erase i, c k := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨h.ne.symm,mem_univ _⟩
  rw [Regular.later,← add_sum_erase univ _ (mem_univ i),if_neg h.lt.not_gt,zero_add,
    ← add_sum_erase (univ.erase i) _ hj,if_neg (lt_irrefl _),zero_add,
    ← add_sum_erase (univ.erase i) c hj]
  congr 1
  refine sum_congr rfl fun k hk => if_pos (h.later k ?_ (mem_erase.mp hk).1)
  exact (mem_erase.mp (mem_erase.mp hk).2).1

end FirstTwo

lemma first_two (hx : StrictMono x) (hb : Admissible x b)
    (hij : i.val+1 = j.val) (hnear : η * (x j-x i) ≤ b i)
    (h₁ : (x j-x i) / 4 ≤ z-x i) (h₂ : z-x i ≤ (x j-x i) / 3) :
    FirstTwo (fun k => |z-x k|) i j := by
  have hd : x i < x j := hx (by omega)
  have hl : 0 < z-x i := by linarith
  have hr : z-x j < 0 := by linarith
  constructor
  · dsimp; rw [abs_of_pos hl,abs_of_neg hr]; linarith
  intro k hk hkj
  dsimp
  rw [abs_of_neg hr,lt_abs]
  rcases hk.lt_or_gt with hk|hk
  · left
    have he := hb.sep i k hk.ne'
    rw [abs_of_pos (sub_pos.mpr (hx hk))] at he
    unfold η at hnear
    linarith only [hnear,hd,h₁,he]
  · right
    have he : x j < x k := hx (by omega)
    linarith

lemma grid_pair (hij : i.val+1 = j.val) (hs : s ∈ Icc (1/4 : ℝ) (1/3)) :
    FirstTwo (fun k => |grid n i+s-grid n k|) i j := by
  have he : grid n j = grid n i+1 := by simp [grid,← hij]
  constructor
  · dsimp
    rw [he,abs_of_pos (by linarith [hs.1] : 0 < grid n i + s-grid n i),
      abs_of_neg (by linarith [hs.2] : grid n i+s-(grid n i+1)<0)]
    linarith [hs.2]
  intro k hk hkj
  dsimp
  rw [he,abs_of_neg (by linarith [hs.2] : grid n i+s-(grid n i+1)<0),lt_abs]
  rcases hk.lt_or_gt with hk|hk
  · left; linarith only [grid_apart hk,hs.1]
  · right
    have hg : grid n j < grid n k := grid_order n (by omega)
    linarith only [he,hg]

end WeightedHilbert.Profile
