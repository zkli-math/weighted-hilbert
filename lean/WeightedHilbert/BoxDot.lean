import Arithmetic.BoxDotData
import WeightedHilbert.Dot
import WeightedHilbert.BoxReal

/-!
# Enclosure by the two packed products

For nonnegative factors, downward rounding of both factors gives a
lower bound. Its product is already an integer on the finer grid.
The same observation with upward rounding gives the other endpoint.
-/
open Finset
namespace WeightedHilbert.Box

private theorem cut_pos : 0 < cut := by norm_num [cut]

private theorem scale_eq : boost*S = cut*cut := by norm_num [boost,S,cut]

private theorem down_ok (a : Box) (ha : 0 ≤ a.lo) : (down48 a:ℤ)*cut ≤ a.lo := by
  rw [down48,Int.toNat_of_nonneg (Int.ediv_nonneg ha cut_pos.le)]
  exact Int.ediv_mul_le _ cut_pos.ne'

private theorem up_ok (a : Box) : a.hi ≤ (up48 a:ℤ)*cut := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (Int.self_le_toNat _) cut_pos.le)
  rw [neg_mul, le_neg]
  exact Int.ediv_mul_le _ cut_pos.ne'

private theorem prod_down {a b : Box} (ha : good a = true) (hb : good b = true) :
    ((down48 a * down48 b : ℕ):ℤ)*boost ≤ (a*b).lo := by
  simp only [good,decide_eq_true_eq] at ha hb
  change _ ≤ (mul a b).lo
  rw [mul]
  dsimp only
  rw [Int.le_ediv_iff_mul_le S_pos, Int.natCast_mul, mul_assoc, scale_eq, mul_mul_mul_comm]
  have h₀ : 0 ≤ (down48 b:ℤ)*cut := mul_nonneg (by positivity) cut_pos.le
  have h₁ := down_ok a ha.1
  have h₂ := down_ok b hb.1
  exact le_min (le_min (mul_le_mul h₁ h₂ h₀ ha.1)
    (mul_le_mul h₁ (h₂.trans hb.2) h₀ ha.1))
    (le_min (mul_le_mul (h₁.trans ha.2) h₂ h₀ (ha.1.trans ha.2))
      (mul_le_mul (h₁.trans ha.2) (h₂.trans hb.2) h₀ (ha.1.trans ha.2)))

private theorem prod_up {a b : Box} (ha : good a = true) (hb : good b = true) :
    (a*b).hi ≤ ((up48 a * up48 b : ℕ):ℤ)*boost := by
  simp only [good,decide_eq_true_eq] at ha hb
  change (mul a b).hi ≤ _
  rw [mul]
  dsimp only
  rw [neg_le,Int.le_ediv_iff_mul_le S_pos, neg_mul, neg_le_neg_iff,
    Int.natCast_mul, mul_assoc, scale_eq, mul_mul_mul_comm]
  have h₀ : 0 ≤ (up48 a:ℤ)*cut := mul_nonneg (by positivity) cut_pos.le
  have h₁ := up_ok a
  have h₂ := up_ok b
  exact max_le (max_le (mul_le_mul (ha.2.trans h₁) (hb.2.trans h₂) hb.1 h₀)
    (mul_le_mul (ha.2.trans h₁) h₂ (hb.1.trans hb.2) h₀))
    (max_le (mul_le_mul h₁ (hb.2.trans h₂) hb.1 h₀)
      (mul_le_mul h₁ h₂ (hb.1.trans hb.2) h₀))

private def terms (g : Box → ℕ) (a b : Triple) : ℕ :=
  g a.x * g b.x + (g a.y * g b.y + g a.z * g b.z)

private theorem cell {a b : Triple} (ha : a.valid = true) (hb : b.valid = true)
    {r : ℝ} (hr : (a.x*b.x + a.y*b.y + a.z*b.z).Contains r) :
    (⟨(terms down48 a b : ℤ)*boost,(terms up48 a b : ℤ)*boost⟩ : Box).Contains r := by
  simp only [Triple.valid,Bool.and_eq_true] at ha hb
  apply hr.weaken
  · dsimp only [terms]
    rw [Int.natCast_add,Int.natCast_add,add_mul,add_mul,← add_assoc]
    exact add_le_add (add_le_add (prod_down ha.1.1 hb.1.1) (prod_down ha.1.2 hb.1.2))
      (prod_down ha.2 hb.2)
  · dsimp only [terms]
    rw [Int.natCast_add,Int.natCast_add,add_mul,add_mul,← add_assoc]
    exact add_le_add (add_le_add (prod_up ha.1.1 hb.1.1) (prod_up ha.1.2 hb.1.2))
      (prod_up ha.2 hb.2)

private theorem flat_sum (g : Box → ℕ) (n : ℕ) (A B : List Triple)
    (hA : A.length = n) (hB : B.length = n) :
    (List.zipWith (· * ·) (A.flatMap (flat g)) (B.flatMap (flat g))).sum =
      ∑ k ∈ range n, terms g A[k]! B[k]! := by
  induction n generalizing A B with
  | zero =>
    simp only [List.length_eq_zero_iff] at hA hB
    simp [hA,hB]
  | succ n ih =>
    cases A with
    | nil => simp at hA
    | cons a A =>
      cases B with
      | nil => simp at hB
      | cons b B =>
        simp only [List.length_cons, Nat.succ.injEq] at hA hB
        rw [Finset.sum_range_succ',add_comm (∑ k ∈ range n, _)]
        simp only [List.flatMap_cons,List.getElem!_cons_succ,List.getElem!_cons_zero]
        rw [← ih _ _ hA hB]
        simp [flat,terms,add_assoc]

private theorem dot_val (g : Box → ℕ) {n : ℕ} (A B : Array Triple)
    (hA : A.size = n) (hB : B.size = n) :
    val ((Tab.dot (A.toList.flatMap (flat g)).toArray (B.toList.flatMap (flat g)).toArray
      : ℤ)*boost) = ∑ k ∈ range n, val ((terms g A[k]! B[k]! : ℤ)*boost) := by
  rw [Tab.Dot.spec,List.toList_toArray,List.toList_toArray,
    flat_sum g n _ _ (by simpa using hA) (by simpa using hB),Nat.cast_sum,Finset.sum_mul]
  simp only [val,Int.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : i < n := Finset.mem_range.mp hi
  have hx : i < A.size := hA.symm ▸ h
  have hy : i < B.size := hB.symm ▸ h
  rw [getElem!_pos A i hx, getElem!_pos B i hy,
    getElem!_pos A.toList i (by simpa),getElem!_pos B.toList i (by simpa),
    Array.getElem_toList,Array.getElem_toList]

theorem dot_spec {n : ℕ} {A B : Array Triple}
    (hA : A.size = n) (hB : B.size = n)
    (hvA : A.all Triple.valid = true) (hvB : B.all Triple.valid = true)
    {f : ℕ → ℝ} (h : ∀ k < n,
      (A[k]!.x * B[k]!.x + A[k]!.y * B[k]!.y + A[k]!.z * B[k]!.z).Contains (f k)) :
    (dot A B).Contains (∑ k ∈ range n, f k) := by
  have hc (k : ℕ) (hk : k ∈ range n) :=
    cell (a := A[k]!) (b := B[k]!)
      (by rw [getElem!_pos _ _ (by simpa [hA] using mem_range.mp hk)]
          exact Array.all_eq_true.mp hvA _ _)
      (by rw [getElem!_pos _ _ (by simpa [hB] using mem_range.mp hk)]
          exact Array.all_eq_true.mp hvB _ _) (h k (mem_range.mp hk))
  unfold dot pack packedDot Contains lower upper
  dsimp only
  rw [dot_val _ _ _ hA hB, dot_val _ _ _ hA hB]
  exact ⟨sum_le_sum fun k hk => (hc k hk).1, sum_le_sum fun k hk => (hc k hk).2⟩

end WeightedHilbert.Box
