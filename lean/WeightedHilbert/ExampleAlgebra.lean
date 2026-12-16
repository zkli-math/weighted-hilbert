import WeightedHilbert.ExampleEstimates

/-!
# From one pair to the complete sum

The integer score includes both orders by a factor of two and an
offset of twice offset for each unordered pair.
-/
noncomputable section
open Finset
namespace WeightedHilbert.Example

variable {p : Site} {L : List Site}

def points (L : List Site) (i : Fin L.length) : ℝ := (L.get i).x
def radii (L : List Site) (i : Fin L.length) : ℝ := (L.get i).r
def weights (L : List Site) (i : Fin L.length) : ℂ := coeff (L.get i)

def line (p : Site) (L : List Site) : ℝ :=
  ∑ i : Fin L.length, term p (L.get i)

def value (L : List Site) : ℝ :=
  ∑ i : Fin L.length, ∑ j : Fin L.length, term (L.get i) (L.get j)

lemma value_eq (L : List Site) : value L = H (points L) (weights L) := by
  simp only [value,term,H,cForm,points,weights,Complex.re_sum]

lemma line_cons (p q : Site) (L : List Site) :
    line p (q::L) = term p q + line p L := by
  change (∑ i : Fin (L.length+1), term p ((q::L).get i)) = _
  rw [Fin.sum_univ_succ]
  rfl

lemma value_cons (p : Site) (L : List Site) :
    value (p::L) = 2*line p L + value L := by
  change (∑ i : Fin (L.length+1), line ((p::L).get i) (p::L)) = _
  rw [Fin.sum_univ_succ]
  change line p (p::L) + (∑ i : Fin L.length, line (L.get i) (p::L)) = _
  simp only [line_cons,term_self,zero_add,Finset.sum_add_distrib]
  rw [show (∑ i, term (L.get i) p) = line p L from
    sum_congr rfl (fun i _ => term_symm (L.get i) p)]
  unfold line value
  ring

lemma row_sum (p : Site) (h : valid (p::L) = true) :
    (row p L:ℝ) ≤ (2*offset:ℝ)*L.length + 2*line p L := by
  induction L with
  | nil =>
    change ((0:ℕ):ℝ) ≤ _
    simp [line]
  | cons q L ih =>
    have hs := List.pairwise_cons.mp (separated h)
    have hp := site_ok h (List.mem_cons_self)
    have hq := site_ok h (List.mem_cons_of_mem p List.mem_cons_self)
    have he := entry_le hp hq (lt_of_apart hp (hs.1 q List.mem_cons_self))
    have hh : valid (p::L) = true := by
      rw [valid_cons,Bool.and_eq_true,Bool.and_eq_true]
      simp only [valid_cons, Bool.and_eq_true] at h
      refine ⟨⟨hp,?_⟩,h.2.2⟩
      cases L with
      | nil => rfl
      | cons a L => exact hs.1 a (by simp)
    rw [row_cons, Nat.cast_add, line_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih hh,he]

theorem score_bound (h : valid L = true) :
    (score L : ℝ) ≤ (offset:ℝ)*L.length*((L.length:ℝ)-1) + H (points L) (weights L) := by
  rw [← value_eq]
  induction L with
  | nil =>
    change ((0:ℕ):ℝ) ≤ _
    simp [value]
  | cons p L ih =>
    have h₁ := row_sum p h
    rw [valid_cons,Bool.and_eq_true] at h
    rw [score_cons,Nat.cast_add,value_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [h₁,ih h.2]

theorem weight_bound (h : valid L = true) :
    W (radii L) (weights L) ≤ (total L : ℝ) := by
  unfold W weight mass radii weights
  induction L with
  | nil =>
    change _ ≤ ((0:ℤ):ℝ)
    simp
  | cons p L ih =>
    rw [valid_cons,Bool.and_eq_true,Bool.and_eq_true] at h
    change (∑ i : Fin (L.length+1), Complex.normSq (coeff ((p::L).get i)) /
      (((p::L).get i).r:ℝ)) ≤ _
    rw [total_cons, Int.cast_add, Fin.sum_univ_succ]
    exact add_le_add (fee_le h.1.1) (ih h.2)

end WeightedHilbert.Example
