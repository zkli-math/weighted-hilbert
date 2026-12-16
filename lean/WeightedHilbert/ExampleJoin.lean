import WeightedHilbert.ExampleCharges

/-!
# Reading off the total weight and the separation in short lists

At a join we need to see only the first site of the following list.
-/

noncomputable section
namespace WeightedHilbert.Example

theorem total_append (L R : List Site) : total (L ++ R) = total L + total R := by
  induction L with
  | nil => exact (Int.zero_add _).symm
  | cons p L ih => rw [List.cons_append,total_cons,ih,total_cons,Int.add_assoc]

theorem valid_append (L R : List Site) (h : valid (L ++ R.take 1) = true)
    (k : valid R = true) : valid (L ++ R) = true := by
  induction L with
  | nil => exact k
  | cons p L ih =>
    rw [List.cons_append,valid_cons,Bool.and_eq_true,Bool.and_eq_true] at h ⊢
    refine ⟨⟨h.1.1,?_⟩,ih h.2⟩
    have e : headOK p (L ++ R) = headOK p (L ++ R.take 1) := by
      cases L <;> cases R <;> rfl
    exact e.trans h.1.2

structure Details (L : List Site) (n : Nat) (w : Int) : Prop where
  size : L.length = n
  ok : valid L = true
  cost : total L = w

theorem Details.more {R : List Site} {m : Nat} {v : Int} (d : Details R m v)
    (L : List Site) (n : Nat) (w : Int) (h : L.length = n)
    (ho : valid (L ++ R.take 1) = true) (he : total L = w) :
    Details (L ++ R) (n+m) (w+v) :=
  ⟨by rw [List.length_append,h,d.size],valid_append L R ho d.ok,by rw [total_append,he,d.cost]⟩

end WeightedHilbert.Example
