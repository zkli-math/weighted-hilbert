import WeightedHilbert.BearingFillGeometry

/-!
# The summed error from the mixed cutoffs

The product of the square roots of the two fourth-order terms is the
symmetric error. Cauchy-Schwarz bounds its square by the charge times
the preceding uniform inverse-square bound.
-/
noncomputable section
namespace WeightedHilbert.Bearing.Fill
open Profile Finset
open scoped Classical

variable {k l n : ℕ} {A : Row k} {B : Row l}

def direct (A : Row k) (B : Row l) := B.h * A.h^3 / (dist A B)^4
def reverseTerm (A : Row k) (B : Row l) := B.h^3 * A.h / (dist A B)^4
def mixedTerm (A : Row k) (B : Row l) := B.h^2 * A.h^2 / (dist A B)^4

lemma direct_nn (hA : Sound A) (hB : Sound B) : 0 ≤ direct A B := by
  unfold direct
  have := hA.hp
  have := hB.hp
  positivity

lemma reverse_nn (hA : Sound A) (hB : Sound B) : 0 ≤ reverseTerm A B := by
  unfold reverseTerm
  have := hA.hp
  have := hB.hp
  positivity

lemma mixed_nn (A : Row k) (B : Row l) : 0 ≤ mixedTerm A B := by
  unfold mixedTerm
  positivity

lemma direct_le (hA : Sound A) (hB : Sound B) : direct A B ≤ tax A B := by
  apply le_add_of_nonneg_right
  exact mul_nonneg hA.nn (div_nonneg (mul_nonneg hB.hp.le hA.hp.le) (sq_nonneg _))

lemma tax_nn (hA : Sound A) (hB : Sound B) : 0 ≤ tax A B :=
  (direct_nn hA hB).trans (direct_le hA hB)

lemma tax_eq (A : Row k) (B : Row l) : tax A B = B.h * expense A (dist A B) := by
  unfold tax expense
  ring

lemma reverse_le (hA : Sound A) (hB : Sound B) (h : apart A B) :
    reverseTerm A B ≤ B.h * A.h / (dist A B)^2 := by
  have hd := dist_pos hA hB h
  have hv := pow_le_pow_left₀ hB.hp.le (dist_right hA h) 2
  unfold reverseTerm
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hv (mul_nonneg hA.hp.le hB.hp.le)]

lemma mixed_eq (hA : Sound A) (hB : Sound B) :
    mixedTerm A B = Real.sqrt (direct A B) * Real.sqrt (reverseTerm A B) := by
  rw [← Real.sqrt_mul (direct_nn hA hB)]
  have he : direct A B * reverseTerm A B = mixedTerm A B ^ 2 := by
    unfold direct reverseTerm mixedTerm
    ring
  rw [he,Real.sqrt_sq (mixed_nn _ _)]

variable {b x : Fin n → ℝ} {s : Finset (Block b)} {T : Block b}

lemma sum_tax_nn (h : Layout x b s) (ht : T ∈ s) :
    0 ≤ ∑ A ∈ s.erase T, tax (row x A) (row x T) :=
  sum_nonneg fun A he => tax_nn (h.regular A (mem_erase.mp he).2) (h.regular T ht)

lemma err_le (h : Layout x b s) (ht : T ∈ s) : (row x T).err ≤ chargeB x s T :=
  le_add_of_nonneg_right (sum_tax_nn h ht)

lemma charge_nn (h : Layout x b s) (ht : T ∈ s) : 0 ≤ chargeB x s T :=
  (h.regular T ht).nn.trans (err_le h ht)

lemma charge_eq (x : Fin n → ℝ) (s : Finset (Block b)) (T : Block b) :
    chargeB x s T = (row x T).err + ∑ A ∈ s.erase T, tax (row x A) (row x T) := rfl

theorem mixed_sum (h : Layout x b s) (ht : T ∈ s) (i : Fin T.len) :
    (∑ A ∈ s.erase T, mixedTerm (row x A) (row x T)) ^ 2 ≤ 20000 * chargeB x s T := by
  let u := fun A : Block b => Real.sqrt (direct (row x A) (row x T))
  let v := fun A : Block b => Real.sqrt (reverseTerm (row x A) (row x T))
  have hB := h.regular T ht
  have he : (∑ A ∈ s.erase T, mixedTerm (row x A) (row x T)) =
      ∑ A ∈ s.erase T, u A * v A :=
    sum_congr rfl fun A ha => mixed_eq (h.regular A (mem_erase.mp ha).2) hB
  have hu : ∑ A ∈ s.erase T, u A ^ 2 ≤ chargeB x s T := by
    rw [charge_eq]
    apply le_trans _ (le_add_of_nonneg_left hB.nn)
    refine sum_le_sum fun A he => ?_
    have hA := h.regular A (mem_erase.mp he).2
    rw [show u A ^ 2 = direct (row x A) (row x T) from Real.sq_sqrt (direct_nn hA hB)]
    exact direct_le hA hB
  have hv : ∑ A ∈ s.erase T, v A ^ 2 ≤ 20000 := by
    apply le_trans _ (far_sum h ht i)
    refine sum_le_sum fun A he => ?_
    obtain ⟨hne,ha⟩ := mem_erase.mp he
    have hA := h.regular A ha
    rw [show v A ^ 2 = reverseTerm (row x A) (row x T) from Real.sq_sqrt (reverse_nn hA hB)]
    exact reverse_le hA hB (h.disjoint A ha T ht hne)
  rw [he,mul_comm (20000:ℝ)]
  exact (sum_mul_sq_le_sq_mul_sq (s.erase T) u v).trans
    (mul_le_mul hu hv (sum_nonneg fun _ _ => sq_nonneg _) (charge_nn h ht))

end WeightedHilbert.Bearing.Fill
