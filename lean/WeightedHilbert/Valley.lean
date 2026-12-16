import WeightedHilbert.InteriorBound
import WeightedHilbert.Statement

/-!
# Lists whose successive gaps decrease and then increase

The condition on the gaps is expressed without a choice of the
point of minimum. It passes to adjacent minima and hence to nearest
spacings. Such a list has no internal regular string.
-/
noncomputable section
open ComplexConjugate Finset
namespace WeightedHilbert
open Strings

variable {n m : ℕ} {x b : Fin n → ℝ}

/-- The entries may stay constant on either side of a minimum. -/
def NoPeak (b : Fin n → ℝ) : Prop :=
  ∀ i j k, i ≤ j → j ≤ k → b j ≤ max (b i) (b k)

def gaps (x : Fin (n+1) → ℝ) (i : Fin n) := x i.succ - x i.castSucc

theorem NoPeak.no_interior (h : NoPeak b) (hp : ∀ i, 0 < b i) (s : Fin n) :
    ¬ Interior b s := by
  rintro ⟨m,l,r,_,_,hl,hr,_,⟨i,hi,hb⟩,⟨k,hk,hc⟩,_⟩
  have h₁ : b i < b l := hb.trans (mul_lt_of_lt_one_left (hp _) sigma_lt_one)
  have h₂ : b k < b r := hc.trans (mul_lt_of_lt_one_left (hp _) sigma_lt_one)
  rcases le_total (b k) (b i) with hki|hik
  · have h₀ := h i l k (by omega) (by omega)
    rw [max_eq_left hki] at h₀
    exact h₁.not_ge h₀
  · have h₀ := h i r k (by omega) (by omega)
    rw [max_eq_right hik] at h₀
    exact h₂.not_ge h₀

section Gaps
variable {x b : Fin (n+1) → ℝ}

/-- Some incident gap is no longer than the nearest distance. -/
lemma Nearest.incident (hb : Nearest x b) (hx : StrictMono x) (i : Fin (n+1)) :
    ∃ j : Fin n, j.val ≤ i.val ∧ i.val ≤ j.val + 1 ∧ gaps x j ≤ b i := by
  obtain ⟨k,hik,he⟩ := hb.attains i
  rcases hik.lt_or_gt with hl|hr
  · let j : Fin n := ⟨i.val,by omega⟩
    have heq : j.castSucc = i := Fin.ext rfl
    have hle : j.succ ≤ k := by change i.val + 1 ≤ k.val; omega
    refine ⟨j,le_rfl,by dsimp [j]; omega,?_⟩
    rw [gaps,heq,← he,abs_sub_comm,abs_of_pos (sub_pos.mpr (hx hl))]
    exact sub_le_sub (hx.monotone hle) le_rfl
  · let j : Fin n := ⟨i.val-1,by omega⟩
    have heq : j.succ = i := Fin.ext (by dsimp [j]; omega)
    have hle : k ≤ j.castSucc := by change k.val ≤ i.val - 1; omega
    refine ⟨j,by dsimp [j]; omega,by dsimp [j]; omega,?_⟩
    rw [gaps,heq,← he,abs_of_pos (sub_pos.mpr (hx hr))]
    exact sub_le_sub le_rfl (hx.monotone hle)

theorem NoPeak.nearest (h : NoPeak (gaps x)) (hx : StrictMono x) (hb : Nearest x b) :
    NoPeak b := by
  intro i j k hij hjk
  rcases hij.eq_or_lt with rfl|hij
  · exact le_max_left _ _
  rcases hjk.eq_or_lt with rfl|hjk
  · exact le_max_right _ _
  obtain ⟨l,hl,_,h₁⟩ := hb.incident hx i
  obtain ⟨r,_,hr,h₂⟩ := hb.incident hx k
  let t : Fin n := ⟨j.val,by omega⟩
  have heq : t.castSucc = j := Fin.ext rfl
  have hadj : j < t.succ := by change j.val < j.val+1; omega
  have hmid : b j ≤ gaps x t := by
    rw [gaps,heq]
    exact (le_max_left _ _).trans (Compression.max_le_gap hx hb.toAdmissible hadj)
  exact hmid.trans ((h l t r (by change l.val ≤ j.val; omega)
    (by change j.val ≤ r.val; omega)).trans (max_le_max h₁ h₂))

theorem valley_of_check {f : Tab.Data.Files} (ht : Tab.Data.verify f = true)
    (hn : 2 ≤ n+1) (hx : StrictMono x) (hg : NoPeak (gaps x)) (u : Fin (n+1) → ℂ) :
    ‖∑ i, ∑ j ∈ univ.erase i, conj (u i) * u j / ((x i - x j : ℝ) : ℂ)‖ ≤
      tabLevel * ∑ i, ‖u i‖^2 / spacing hn x i := by
  have hb := nearest_spacing hn hx.injective
  have h := no_interior_of_check ht (by omega) hx hb ((hg.nearest hx hb).no_interior hb.pos) u
  rw [off_diagonal,norm_hilbertSum]
  simpa only [W,weight,mass,Complex.normSq_eq_norm_sq] using h

end Gaps

end WeightedHilbert
