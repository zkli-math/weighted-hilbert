import WeightedHilbert.BearingFillPotentials

/-!
# Uniform inverse-square bound

For any site in the observing row the scalar interval increment on a
different row bounds its length divided by the squared distance of the
closest sites, up to a fixed factor. Here all rows can be used, including
those omitted from the ideal cover.
-/
noncomputable section
namespace WeightedHilbert.Bearing.Fill
open Profile Finset
open scoped Classical

variable {k l n : ℕ} {A : Row k} {B : Row l}

lemma dist_ge (h : apart A B) : A.h + B.h ≤ dist A B := by
  apply le_add_of_nonneg_right
  rcases h with h|h
  · exact (sub_nonneg.mpr h).trans (le_max_right _ _)
  · exact (sub_nonneg.mpr h).trans (le_max_left _ _)

lemma dist_pos (hA : Sound A) (hB : Sound B) (h : apart A B) : 0 < dist A B :=
  (add_pos hA.hp hB.hp).trans_le (dist_ge h)

lemma dist_left (hB : Sound B) (h : apart A B) : A.h ≤ dist A B :=
  (le_add_of_nonneg_right hB.hp.le).trans (dist_ge h)

lemma dist_right (hA : Sound A) (h : apart A B) : B.h ≤ dist A B :=
  (le_add_of_nonneg_left hA.hp.le).trans (dist_ge h)

lemma away_dist (hA : Sound A) (hB : Sound B) (h : apart A B) (i j : Fin l) :
    away A (B.x i) (B.x j) (dist A B) := by
  have ao := row_order hA
  have bo := row_order hB
  rcases h with h|h
  · right
    rw [dist,max_eq_right (by linarith)]
    linarith only [hB.lo i]
  · left
    rw [dist,max_eq_left (by linarith)]
    linarith only [hB.hi j]

lemma site_exterior (hB : Sound B) (h : apart A B) (i : Fin l) :
    A.right < B.x i ∨ B.x i < A.left :=
  h.imp (fun e => e.trans_lt (site_interior hB i).1) (fun e => (site_interior hB i).2.trans_le e)

lemma endpoints_ne (hA : Sound A) (hB : Sound B) (h : apart A B) (i : Fin l) :
    B.x i ≠ A.left ∧ B.x i ≠ A.right := by
  have hA' := row_order hA
  rcases site_exterior hB h i with he|he
  · exact ⟨(hA'.trans_lt he).ne',he.ne'⟩
  · exact ⟨he.ne,(he.trans_le hA').ne⟩

lemma outside_size (hA : Sound A) (hB : Sound B) (h : apart A B) (i : Fin l) :
    A.h / (dist A B)^2 ≤ 10000 * A.outside (B.x i) := by
  let p := B.x i
  have hl : B.left < p := (site_interior hB i).1
  have hr : p < B.right := (site_interior hB i).2
  have ha := row_order hA
  have hb := row_order hB
  have hd := dist_pos hA hB h
  have hd₁ : A.left - B.right ≤ dist A B := by
    exact le_trans (le_max_left _ _) (le_add_of_nonneg_left (add_pos hA.hp hB.hp).le)
  have hd₂ : B.left - A.right ≤ dist A B := by
    exact le_trans (le_max_right _ _) (le_add_of_nonneg_left (add_pos hA.hp hB.hp).le)
  have ha' : A.right - A.left ≤ 45*dist A B := by
    linarith only [row_upper hA,dist_left hB h]
  have hb' : B.right - B.left ≤ 45*dist A B := by
    linarith only [row_upper hB,dist_right hA h]
  have h₁ : |A.left-p| ≤ 100 * dist A B := by
    apply abs_sub_le_iff.mpr
    constructor <;> linarith only [ha',hb',ha,hb,hl,hr,hd,hd₁,hd₂]
  have h₂ : |A.right-p| ≤ 100 * dist A B := by
    apply abs_sub_le_iff.mpr
    constructor <;> linarith only [ha',hb',ha,hb,hl,hr,hd,hd₁,hd₂]
  have hp : 0 < (A.left-p)*(A.right-p) := by
    rcases site_exterior hB h i with he|he
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (ha.trans_lt he)) (sub_neg.mpr he)
    · exact mul_pos (sub_pos.mpr he) (sub_pos.mpr (he.trans_le ha))
  have hu : (A.left-p)*(A.right-p) ≤ 10000*(dist A B)^2 := by
    have h' := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
    rw [← abs_mul, abs_of_pos hp] at h'
    exact h'.trans_eq (by ring)
  have hfrac : A.outside p = (A.right-A.left) / ((A.left-p)*(A.right-p)) := by
    have h₃ : A.left-p ≠ 0 := left_ne_zero_of_mul hp.ne'
    have h₄ : A.right-p ≠ 0 := right_ne_zero_of_mul hp.ne'
    unfold Row.outside
    field_simp
    ring
  change A.h / (dist A B)^2 ≤ 10000 * A.outside p
  rw [hfrac, ← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_ne_zero hd.ne') hp]
  have hw : A.h ≤ A.right - A.left := by linarith only [row_length hA,hA.hp]
  exact (mul_le_mul hw hu hp.le (sub_nonneg.mpr ha)).trans_eq (by ring)

lemma inside_size (hB : Sound B) (i : Fin l) : B.h * B.inside (B.x i) ≤ 2 := by
  have hl : B.h ≤ B.x i - B.left := by linarith only [hB.lo i]
  have hr : B.h ≤ B.right - B.x i := by linarith only [hB.hi i]
  rw [Row.inside]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (one_div_le_one_div_of_le hB.hp hl)
    (one_div_le_one_div_of_le hB.hp hr)) hB.hp.le)
  have hh := hB.hp.ne'
  field_simp
  norm_num

variable {b x : Fin n → ℝ} {s : Finset (Block b)} {T : Block b}

lemma far_sum (h : Layout x b s) (ht : T ∈ s) (i : Fin T.len) :
    (∑ A ∈ s.erase T, (row x T).h * (row x A).h / (dist (row x A) (row x T))^2) ≤
      20000 := by
  let B := row x T
  have hB : Sound B := h.regular T ht
  have hp := site_interior hB i
  have hh := exterior_bound h ht (Subset.refl (s.erase T))
    (reciprocal_potential hp.1 hp.2)
  simp_rw [reciprocal_inside,reciprocal_outside] at hh
  calc
    _ ≤ 10000 * B.h * ∑ A ∈ s.erase T, (row x A).outside (B.x i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun A he => ?_
      obtain ⟨hne,ha⟩ := mem_erase.mp he
      have hb := outside_size (h.regular A ha) hB (h.disjoint _ ha _ ht hne) i
      change B.h * (row x A).h / (dist (row x A) B)^2 ≤ _
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left hb hB.hp.le).trans_eq (by ring)
    _ ≤ 10000 * B.h * B.inside (B.x i) :=
      mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num) hB.hp.le)
    _ ≤ 20000 := by linarith only [inside_size hB i]

end WeightedHilbert.Bearing.Fill
