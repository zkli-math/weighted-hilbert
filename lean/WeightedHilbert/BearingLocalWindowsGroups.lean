import WeightedHilbert.BearingLocal

/-!
# Groups of K original positions

Restricting to the permitted sites takes place after numbering the groups.
The test on a neighboring pair uses real moduli on the left and purely
imaginary coefficients on the right. It costs the sum of the two group
prices.
-/
noncomputable section
namespace WeightedHilbert.Bearing.Band.Local.Window
open Finset
open scoped Classical

variable {n K : ℕ} {b x P : Fin n → ℝ} {u : Fin n → ℂ} {s : Finset (Fin n)}

def label (K : ℕ) (i : Fin n) := i.val / K

def sites (s : Finset (Fin n)) (K t : ℕ) := s.filter fun i => label K i = t

def slice (u : Fin n → ℂ) (K t : ℕ) (i : Fin n) : ℂ :=
  if label K i = t then u i else 0

def adjacent (u : Fin n → ℂ) (K t : ℕ) (i : Fin n) : ℂ :=
  if label K i = t then (‖u i‖:ℂ) else
    if label K i = t+1 then Complex.I * (‖u i‖:ℂ) else 0

lemma site_count (hK : 1 ≤ K) (s : Finset (Fin n)) (t : ℕ) :
    (sites s K t).card ≤ K := by
  apply le_trans _ (card_range K).le
  refine card_le_card_of_injOn (fun i => i.val % K) (fun i _ => mem_range.mpr (Nat.mod_lt _ hK)) ?_
  intro i hi j hj he
  have h₁ : i.val / K = t := (mem_filter.mp hi).2
  have h₂ : j.val / K = t := (mem_filter.mp hj).2
  apply Fin.ext
  rw [← Nat.mod_add_div i.val K, ← Nat.mod_add_div j.val K, h₁, h₂, show i.val%K=j.val%K from he]

lemma slice_list (hu : OnList u s) (K t : ℕ) : OnList (slice u K t) (sites s K t) := by
  intro i hi
  by_cases h : label K i = t
  · rw [slice,if_pos h] at hi
    exact mem_filter.mpr ⟨hu i hi,h⟩
  · exact (hi (if_neg h)).elim

lemma adjacent_list (hu : OnList u s) (K t : ℕ) :
    OnList (adjacent u K t) (sites s K t ∪ sites s K (t+1)) := by
  intro i hi
  have hmem : i ∈ s := hu i (fun h => hi (by simp [adjacent,h]))
  by_cases h : label K i = t
  · exact mem_union_left _ (mem_filter.mpr ⟨hmem,h⟩)
  by_cases h' : label K i = t+1
  · exact mem_union_right _ (mem_filter.mpr ⟨hmem,h'⟩)
  exact (hi (by simp [adjacent,h,h'])).elim

lemma price_nn (hb : Admissible x b) (hP : ∀ i, 0 ≤ P i) (u : Fin n → ℂ) : 0 ≤ pay b P u :=
  sum_nonneg fun i _ => mul_nonneg (Profile.size_nonneg hb.pos u i) (hP i)

lemma slice_cost (b P : Fin n → ℝ) (u : Fin n → ℂ) (K t : ℕ) :
    pay b P (slice u K t) =
      ∑ i, if label K i = t then Profile.sizeOf b u i * P i else 0 := by
  apply sum_congr rfl
  intro i _
  by_cases h : label K i = t <;> simp [Profile.sizeOf,mass,slice,h]

lemma adjacent_cost (b P : Fin n → ℝ) (u : Fin n → ℂ) (K t : ℕ) :
    pay b P (adjacent u K t) = pay b P (slice u K t) + pay b P (slice u K (t+1)) := by
  rw [slice_cost,slice_cost,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : label K i = t
  · simp [Profile.sizeOf,mass,adjacent,h,Complex.normSq_ofReal,← sq,Complex.sq_norm]
  by_cases h' : label K i = t+1
  · simp [Profile.sizeOf,mass,adjacent,h',Complex.normSq_mul,Complex.normSq_ofReal,← sq,Complex.sq_norm]
  · simp [Profile.sizeOf,mass,adjacent,h,h']

lemma label_lt (K : ℕ) (i : Fin n) : label K i < n :=
  (Nat.div_le_self i.val K).trans_lt i.isLt

lemma total_price (b P : Fin n → ℝ) (u : Fin n → ℂ) (K : ℕ) {N : ℕ} (hN : n ≤ N) :
    ∑ t ∈ range N, pay b P (slice u K t) = pay b P u := by
  simp_rw [slice_cost]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq,if_pos (mem_range.mpr ((label_lt K i).trans_le hN))]

lemma next_price (hb : Admissible x b) (hP : ∀ i, 0 ≤ P i) (u : Fin n → ℂ) (K : ℕ) :
    ∑ t ∈ range n, pay b P (slice u K (t+1)) ≤ pay b P u := by
  have h := total_price b P u K (Nat.le_succ n)
  rw [sum_range_succ'] at h
  exact (le_add_of_nonneg_right (price_nn hb hP (slice u K 0))).trans_eq h

end WeightedHilbert.Bearing.Band.Local.Window
