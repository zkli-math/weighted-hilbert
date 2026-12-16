import WeightedHilbert.BearingLocalSelectKeys

/-!
# Exact finite averages over the labels

Swapping two values at a single coordinate preserves a sum over
all labelings. Thus the sum restricted to one prescribed value
is exactly a forty-third of the original sum. Applying this to
a second coordinate counts the joint event.
-/
noncomputable section
open Finset
namespace WeightedHilbert.Bearing.Band.Local.Draw

variable {n : ℕ} {i j : Fin n}

def swapAt (i : Fin n) (a b : Fin 43) : Labels n ≃ Labels n :=
  Equiv.piCongrRight (fun k : Fin n => if k = i then Equiv.swap a b else Equiv.refl _)

lemma swap_self (i : Fin n) (a b : Fin 43) (l : Labels n) :
    swapAt i a b l i = Equiv.swap a b (l i) := by
  simp [swapAt,Equiv.piCongrRight_apply,Pi.map]

lemma swap_other (h : i ≠ j) (a b : Fin 43) (l : Labels n) :
    swapAt i a b l j = l j := by
  simp [swapAt,Equiv.piCongrRight_apply,Pi.map,h.symm]

lemma uniform (i : Fin n) (a : Fin 43) (f : Labels n → ℝ)
    (hf : ∀ b l, f (swapAt i a b l) = f l) :
    43 * (∑ l : Labels n, if l i = a then f l else 0) = ∑ l, f l := by
  have he (b : Fin 43) :
      (∑ l : Labels n, if l i = a then f l else 0) =
        ∑ l : Labels n, if l i = b then f l else 0 := by
    refine Fintype.sum_equiv (swapAt i a b) _ _ fun l => ?_
    have he' : Equiv.swap a b (l i) = b ↔ l i = a := by
      constructor
      · intro h
        exact (Equiv.swap a b).injective (h.trans (Equiv.swap_apply_left a b).symm)
      · exact fun h => by rw [h,Equiv.swap_apply_left]
    simp only [swap_self,he',hf]
  calc
    _ = ∑ _ : Fin 43, ∑ l : Labels n, if l i = a then f l else 0 := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num
    _ = ∑ b : Fin 43, ∑ l : Labels n, if l i = b then f l else 0 :=
      sum_congr rfl (fun b _ => he b)
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun l _ => Fintype.sum_ite_eq (l i) (fun _ => f l)

def count (n : ℕ) : ℝ := Fintype.card (Labels n)

lemma count_pos (n : ℕ) : 0 < count n := Nat.cast_pos.mpr Fintype.card_pos

lemma one (i : Fin n) (a : Fin 43) (d : ℝ) :
    43 * (∑ l : Labels n, if l i = a then d else 0) = count n * d := by
  rw [uniform i a (fun _ => d) (fun _ _ => rfl),sum_const,card_univ,nsmul_eq_mul]
  rfl

lemma two (h : i ≠ j) (a b : Fin 43) (d : ℝ) :
    43^2 * (∑ l : Labels n, if l i = a then (if l j = b then d else 0) else 0) =
      count n * d := by
  let f (l : Labels n) := if l j = b then d else 0
  have hf : ∀ c l, f (swapAt i a c l) = f l := by
    intro c l
    unfold f
    rw [swap_other h]
  rw [sq,mul_assoc,uniform i a f hf]
  exact one j b d

end WeightedHilbert.Bearing.Band.Local.Draw
