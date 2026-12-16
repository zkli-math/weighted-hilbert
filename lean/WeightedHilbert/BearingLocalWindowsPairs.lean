import WeightedHilbert.BearingLocalWindowsGroups

/-!
# Decomposing the band into whole groups and neighboring groups

The signed Hilbert form has the same normalization as the full band,
with both orders of each pair represented by a single increasing pair.
The cutoff includes pairs separated by exactly K positions.
-/
noncomputable section
namespace WeightedHilbert.Bearing.Band.Local.Window
open Finset ComplexConjugate
open scoped Classical

variable {n K : ℕ}

lemma full_pair (x : Fin n → ℝ) (u : Fin n → ℂ) (i j : Fin n) :
    term x u n i j + term x u n j i =
      2 * (Complex.I * conj (u i) * u j / ((x i - x j : ℝ) : ℂ)).re := by
  have h₁ : j.val ≤ i.val+n := by omega
  have h₂ : i.val ≤ j.val+n := by omega
  have hsym : (conj (u j)*u i).im = -(conj (u i)*u j).im := by
    simp only [Complex.mul_im, Complex.conj_im, Complex.conj_re]
    ring
  rw [Complex.div_ofReal_re, mul_assoc, Complex.I_mul_re]
  rcases lt_trichotomy i j with h|h|h
  · rw [term, term, if_pos ⟨h,h₁⟩, if_neg (fun e => h.asymm e.1),
      ← neg_sub (x i) (x j),div_neg]
    ring
  · subst j
    simp [term]
  · rw [term, term, if_neg (fun e => h.asymm e.1),if_pos ⟨h,h₂⟩,hsym]
    ring

lemma full (x : Fin n → ℝ) (u : Fin n → ℂ) : partialSum x u n = H x u := by
  have h : (∑ i, ∑ j, (term x u n i j + term x u n j i)) =
      ∑ i, ∑ j, 2 * (Complex.I * conj (u i) * u j / ((x i-x j : ℝ) : ℂ)).re :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => full_pair x u i j
  have hs : (∑ i, ∑ j, term x u n j i) = ∑ i, ∑ j, term x u n i j := sum_comm
  simp only [sum_add_distrib, ← mul_sum, hs] at h
  simp only [partialSum,H,cForm,Complex.re_sum]
  linarith only [h]

def between (x : Fin n → ℝ) (u : Fin n → ℂ) (K t : ℕ) (i j : Fin n) : ℝ :=
  if label K i = t ∧ label K j = t+1 then term x u K i j else 0

lemma same_width (hK : 1 ≤ K) (i j : Fin n) (h : label K j = label K i) :
    j.val ≤ i.val+K := by
  have he := Nat.lt_div_mul_add (a := j.val) (b := K) hK
  rw [show j.val/K = i.val/K from h] at he
  exact he.le.trans (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

lemma neighbor (hK : 1 ≤ K) (i j : Fin n) (h : i < j) (hw : j.val ≤ i.val+K) :
    label K j = label K i ∨ label K j = label K i + 1 := by
  have h₁ : label K i ≤ label K j := Nat.div_le_div_right h.le
  have h₂ : label K j ≤ (i.val+K)/K := Nat.div_le_div_right hw
  rw [Nat.add_div_right _ hK] at h₂
  unfold label at *
  omega

lemma split_pair (hK : 1 ≤ K) (x : Fin n → ℝ) (u : Fin n → ℂ)
    (t : ℕ) (i j : Fin n) :
    term x (slice u K t) n i j + between x u K t i j =
      if label K i = t then term x u K i j else 0 := by
  by_cases hi : label K i = t
  · rw [if_pos hi]
    by_cases hij : i < j
    · have hn : j.val ≤ i.val+n := by omega
      by_cases hj : label K j = t
      · have hw := same_width hK i j (hj.trans hi.symm)
        simp [between,term,slice,hi,hj,hij,hn,hw]
      by_cases hj' : label K j = t+1
      · simp only [between,if_pos (And.intro hi hj'),term,slice,if_pos hi,
          if_neg hj, mul_zero,Complex.zero_im,zero_div,ite_self,zero_add]
      have hw : ¬ j.val ≤ i.val+K := by
        intro h
        rcases neighbor hK i j hij h with he|he
        · exact hj (he.trans hi)
        exact hj' (by rw [he,hi])
      simp [between,term,slice,hj,hw]
    · simp [between,term,hij]
  · simp [term,slice,between,hi]

lemma decomposition (hK : 1 ≤ K) (x : Fin n → ℝ) (u : Fin n → ℂ) :
    partialSum x u K = ∑ t ∈ range n, (H x (slice u K t) + ∑ i, ∑ j, between x u K t i j) := by
  have h (t : ℕ) : H x (slice u K t) + ∑ i, ∑ j, between x u K t i j =
      ∑ i, ∑ j, if label K i = t then term x u K i j else 0 := by
    rw [← full,partialSum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => split_pair hK x u t i j
  simp_rw [h]
  rw [sum_comm (s := range n)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_ite_eq,if_pos (mem_range.mpr (label_lt K i))]

end WeightedHilbert.Bearing.Band.Local.Window
