import WeightedHilbert.PencilRemainder

/-!
# Finite quadratic forms and the signed square identity
-/
noncomputable section
open ComplexConjugate
namespace WeightedHilbert.Pencil

abbrev Entries := ℕ → ℕ → ℂ

def entries (a : Table) : Entries := fun i j => embed (a i j)

def quadratic {n : ℕ} (b : Entries) (u : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, conj (u i) * b i j * u j

def value {n : ℕ} (a : Table) (u : Fin n → ℂ) : ℝ :=
  (quadratic (entries a) u).re

def row {k : ℕ} (a : Table) (v : Fin k → ℂ) : ℂ :=
  ∑ i : Fin k, entries a k i * v i

def restrict {k : ℕ} (u : Fin (k+1) → ℂ) : Fin k → ℂ := fun i => u i.castSucc

variable {k : ℕ}

theorem quadratic_mul (b : Entries) (z : ℂ) (v : Fin k → ℂ) :
    quadratic (fun i j => z * b i j) v = z * quadratic b v := by
  unfold quadratic
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem quadratic_sub (b c : Entries) (v : Fin k → ℂ) :
    quadratic (fun i j => b i j - c i j) v = quadratic b v - quadratic c v := by
  simp only [quadratic, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem quadratic_add (b c : Entries) (v : Fin k → ℂ) :
    quadratic (fun i j => b i j + c i j) v = quadratic b v + quadratic c v := by
  simp only [quadratic, mul_add, add_mul, Finset.sum_add_distrib]

theorem quadratic_diag (z : ℂ) (v : Fin k → ℂ) :
    quadratic (fun i j => if i = j then z else 0) v =
      z * ((∑ i, mass v i : ℝ) : ℂ) := by
  unfold quadratic
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, ← Fin.ext_iff,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, mass, Complex.normSq_eq_conj_mul_self]
  ring

theorem quadratic_row (a : Table) (v : Fin k → ℂ) :
    quadratic (fun i j => conj (entries a k i) * entries a k j) v =
      conj (row a v) * row a v := by
  unfold quadratic row
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]
  ring

theorem quadratic_split {a : Table} (h : Symm (k+1) a) (u : Fin (k+1) → ℂ) :
    quadratic (entries a) u = quadratic (entries a) (restrict u) +
      conj (row a (restrict u)) * u (Fin.last k) +
      (conj (u (Fin.last k)) * row a (restrict u) +
      conj (u (Fin.last k)) * (((a k k).1 : ℝ) : ℂ) * u (Fin.last k)) := by
  unfold quadratic
  rw [Fin.sum_univ_castSucc]
  simp_rw [Fin.sum_univ_castSucc (n := k)]
  rw [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) (congrArg₂ (· + ·) ?_ ?_)
  · unfold row
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    change conj (u i.castSucc) * embed (a i.castSucc (Fin.last k)) * u (Fin.last k) =
      conj (embed (a k i)) * conj (u i.castSucc) * u (Fin.last k)
    rw [h.conj i.castSucc (Fin.last k), mul_comm (conj (u i.castSucc))]
    rfl
  · unfold row
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc]
    rfl
  · unfold entries
    rw [h.diagonal (Fin.last k)]
    rfl

def pivot (a : Table) (k : ℕ) : ℝ := (a k k).1

theorem quadratic_reduce (pos : Bool) (a : Table) (v : Fin k → ℂ) :
    (pivot a k : ℂ) * quadratic (entries (reduceAt pos a k)) v =
      (pivot a k : ℂ) * quadratic (entries a) v - conj (row a v) * row a v +
      quadratic (err a k) v +
      ((pivot a k * shift pos k * ∑ i, mass v i : ℝ) : ℂ) := by
  have he : (fun i j => (pivot a k : ℂ) * entries (reduceAt pos a k) i j) =
      (fun i j => (pivot a k : ℂ) * entries a i j - conj (entries a k i) * entries a k j +
        err a k i j + if i = j then (pivot a k : ℂ) * ↑(shift pos k) else 0) :=
    funext fun i => funext fun j => entry_identity pos a k i j
  rw [← quadratic_mul, he, quadratic_add, quadratic_add, quadratic_sub, quadratic_mul,
    quadratic_row, quadratic_diag, Complex.ofReal_mul, Complex.ofReal_mul]

/-- Exact square identity including the signed diagonal shift and remainder. -/
theorem square {a : Table} (h : Symm (k+1) a) (pos : Bool) (u : Fin (k+1) → ℂ) :
    pivot a k * value a u + (quadratic (err a k) (restrict u)).re +
      pivot a k * shift pos k * (∑ i, mass (restrict u) i) =
    pivot a k * value (reduceAt pos a k) (restrict u) +
      Complex.normSq ((pivot a k : ℂ) * u (Fin.last k) + row a (restrict u)) := by
  have hc :
      (pivot a k : ℂ) * quadratic (entries a) u + quadratic (err a k) (restrict u) +
        ((pivot a k * shift pos k * (∑ i, mass (restrict u) i) : ℝ) : ℂ) =
      (pivot a k : ℂ) * quadratic (entries (reduceAt pos a k)) (restrict u) +
        ↑(Complex.normSq ((pivot a k : ℂ) * u (Fin.last k) + row a (restrict u))) := by
    rw [quadratic_split h, quadratic_reduce pos a (restrict u), Complex.normSq_eq_conj_mul_self,
      map_add, map_mul, Complex.conj_ofReal]
    unfold pivot
    ring
  have hr := congrArg Complex.re hc
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at hr
  exact hr

theorem quadratic_err_le {a : Table} (v : Fin k → ℂ) (hp : 0 < (a k k).1) :
    |(quadratic (err a k) v).re| ≤ pivot a k * (2 * (k : ℝ)) * ∑ i, mass v i := by
  have hp' : 0 < pivot a k := Int.cast_pos.mpr hp
  have ht (i j : Fin k) :
      |(conj (v i) * err a k i j * v j).re| ≤ pivot a k * (mass v i + mass v j) := by
    apply le_trans (Complex.abs_re_le_norm _)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (err_le a k i j hp) (norm_nonneg (v i))) (norm_nonneg (v j))) ?_
    unfold mass
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    change ‖v i‖ * (2 * pivot a k) * ‖v j‖ ≤ _
    nlinarith [mul_nonneg hp'.le (sq_nonneg (‖v i‖ - ‖v j‖))]
  unfold quadratic
  simp_rw [Complex.re_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ht i j)) ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

end WeightedHilbert.Pencil
