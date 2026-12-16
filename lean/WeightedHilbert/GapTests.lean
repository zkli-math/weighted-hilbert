import WeightedHilbert.GapPair

/-!
# The tests on the partially shortened configuration

We use the rows selected for the fully shortened list. Their exponents
are evaluated at the actual ratios of the intermediate list.
-/
noncomputable section
open Set
namespace WeightedHilbert.Gap
open Strings Stopping

variable {n : ℕ} {x y z b : Fin n → ℝ} {i j : Fin n} {r l : Fin n → Ray}
    {E : Ends} {a : ℝ}

def target (x b : Fin n → ℝ) (r l : Fin n → Ray) (i j : Fin n) : ℝ :=
  size (b i) (b j) (x j-x i) (r i) (l i) (r j) (l j)

def Partial (x b y : Fin n → ℝ) (r l : Fin n → Ray) :=
  ∀ i j : Fin n, i.val+1 = j.val → y j - y i = target x b r l i j

theorem discount_comm (u v : Ray) (δ : ℝ) : discount u v δ = discount v u δ := by
  simp only [discount,Modest]
  split_ifs <;> first | rfl | linarith

theorem directions (hx : StrictMono x) (hb : Admissible x b)
    (hc : ClosedGaps n z b) (hy : Partial x b y r l)
    (hr : Linked E (envelope a) 2 2 (forward z b) (backward z b) r l)
    (hp : Pairs E b a id (forward z b) (backward z b) r l)
    (hij : i.val + 1 = j.val) :
    Direction (r i) (l i) (r j) (l j) (forward y b i) (backward y b j) (right x b i) ∧
    Direction (l j) (r j) (l i) (r i) (backward y b j) (forward y b i) (left x b j) := by
  have hlt : i < j := by omega
  have hgap := Compression.max_le_gap hx hb hlt
  have hd : 0 < max (b i) (b j) := lt_max_of_lt_left (hb.pos i)
  rw [right_eq hij,left_eq hij]
  have hg := hy i j hij
  unfold target size at hg
  split at hg
  · rename_i hk
    have hu : η < min (forward z b i) (backward z b j) := by
      rw [forward_eq hij,backward_eq hij,hc _ _ hij,min_div_div_right hd.le,lt_div_iff₀ hd]
      exact hk.1
    have hmodel := (hp i j hij hu).resolve_left hk.2
    obtain ⟨hu,hv,hl⟩ := adjust_ratio hk.1 (hb.pos i) (hb.pos j) hgap
    rw [forward_eq hij,backward_eq hij,hg]
    exact two_models hmodel hu hv hl
  · rename_i hk
    have heq : y j-y i = z j-z i := hg.trans (hc i j hij).symm
    have he : forward y b i = forward z b i := by rw [forward_eq hij,forward_eq hij,heq]
    have hf : backward y b j = backward z b j := by rw [backward_eq hij,backward_eq hij,heq]
    rw [he,hf]
    obtain ⟨hi,hj⟩ := old_price (d := x j-x i) hk
    obtain ⟨fr,tr,fl,tl⟩ := hr.next i j hij
    refine ⟨same (hr.goodR i) fr tr hi,same (hr.goodL j) fl tl ?_⟩
    rwa [discount_comm]

theorem tests (hx : StrictMono x) (hb : Admissible x b)
    (hc : ClosedGaps n z b) (hy : Partial x b y r l) (hM : 0 ≤ E.M 2)
    (hr : Linked E (envelope a) 2 2 (forward z b) (backward z b) r l)
    (hp : Pairs E b a id (forward z b) (backward z b) r l) :
    Tests y b (envelope a) (newR x b r l) (newL x b r l) (forward y b) (backward y b) := by
  have hh := fun {i j : Fin n} (h : i.val+1 = j.val) => directions hx hb hc hy hr hp h
  refine ⟨?_,?_,fun i => budget hx hb i (hr.budget i),?_,?_,?_⟩
  · intro i
    refine good_debit ?_ _
    by_cases h : i.val+1 < n
    · exact (hh (j := ⟨i.val+1,h⟩) rfl).1.good
    · have hi : i.val+1 = n := by omega
      rw [forward_end hi,← forward_end (x := z) (b := b) hi]
      exact hr.goodR i
  · intro j
    refine good_debit ?_ _
    by_cases h : 0 < j.val
    · exact (hh (i := ⟨j.val-1,by omega⟩) (j := j) (by dsimp; omega)).2.good
    · have hj : j.val = 0 := by omega
      rw [backward_end hj,← backward_end (x := z) (b := b) hj]
      exact hr.goodL j
  · intro i hi
    refine ⟨forward_end hi,?_⟩
    rw [newR,right_end hi,discount_zero]
    change A (r i) 1 ≤ (r i).T - 0
    rw [sub_zero]
    exact sub_nonneg.mp (hM.trans (hr.right i hi).1.reserve)
  · intro j hj
    refine ⟨backward_end hj,?_⟩
    rw [newL,left_end hj,discount_zero]
    change A (l j) 1 ≤ (l j).T - 0
    rw [sub_zero]
    exact sub_nonneg.mp (hM.trans (hr.left j hj).1.reserve)
  intro i j hij
  obtain ⟨h₁,h₂⟩ := hh hij
  refine ⟨forward_eq hij,backward_eq hij,h₁.first,h₁.tail,?_,h₂.tail⟩
  change A (l j) (backward y b j) + backward y b j * B (l i) (r i) (forward y b i)
    (forward y b i) ≤ (l j).T - discount (r j) (l j) (left x b j)
  rw [discount_comm]
  exact h₂.first

end WeightedHilbert.Gap
