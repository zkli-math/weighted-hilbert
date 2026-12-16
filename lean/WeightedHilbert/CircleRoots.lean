import WeightedHilbert.SievePeriodic

/-!
# The m roots of a point on the circle

All sums here are finite. The proof uses just the identity for a
finite geometric sum, first for the individual powers of the roots
and then for their Cauchy kernel.
-/
noncomputable section
open Finset Real ComplexConjugate
open scoped Classical
namespace WeightedHilbert.Sieve.Lift
open Dirichlet
variable {ι : Type} [Fintype ι] {x b : ι → ℝ} {m n : ℕ} {a τ A : ℝ}

def unit (x : ℝ) := Complex.exp (↑x * (2*↑π*Complex.I))
def point (x : ℝ) (l : Fin m) : ℝ := (x+l.val)/m
def root (x : ℝ) (l : Fin m) : ℂ := unit (point x l)

@[simp] lemma unit_zero : unit 0 = 1 := by simp [unit]
@[simp] lemma unit_int (k : ℤ) : unit k = 1 := by
  rw [unit,Complex.ofReal_intCast,Complex.exp_int_mul_two_pi_mul_I]
@[simp] lemma unit_nat (k : ℕ) : unit k = 1 := by
  rw [unit,Complex.ofReal_natCast,Complex.exp_nat_mul_two_pi_mul_I]

lemma norm_unit (x : ℝ) : ‖unit x‖ = 1 := by simp [unit,Complex.norm_exp]
lemma unit_ne (x : ℝ) : unit x ≠ 0 := Complex.exp_ne_zero _
lemma norm_root (x : ℝ) (l : Fin m) : ‖root x l‖ = 1 := norm_unit _
lemma root_ne (x : ℝ) (l : Fin m) : root x l ≠ 0 := unit_ne _

lemma unit_add (x y : ℝ) : unit (x+y) = unit x * unit y := by
  rw [unit,unit,unit,Complex.ofReal_add,add_mul,Complex.exp_add]
lemma unit_sub (x y : ℝ) : unit (x-y) = unit x / unit y := by
  rw [unit,unit,unit,Complex.ofReal_sub,sub_mul,Complex.exp_sub]
lemma unit_pow (x : ℝ) (n : ℕ) : unit x ^ n = unit (n*x) := by
  rw [unit,unit,← Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_natCast]
  congr 1; ring

lemma unit_conj (x : ℝ) : conj (unit x) = (unit x)⁻¹ := by
  rw [unit,← Complex.exp_conj,← Complex.exp_neg]
  simp [map_ofNat]

lemma ratio_unit (x y : ℝ) : ratio x y = unit y / unit x := by
  rw [← unit_sub,unit,ratio,frequency,P]
  push_cast
  congr 1; ring

lemma unit_small {x : ℝ} (h : 0 < x) (h' : x < 1) : unit x ≠ 1 := by
  intro he
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp he
  have ht : (2*↑π*Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have heq : x = (k:ℝ) := by exact_mod_cast mul_right_cancel₀ ht hk
  rw [heq] at h h'
  have h₁ : 0 < k := by exact_mod_cast h
  have h₂ : k < 1 := by exact_mod_cast h'
  omega

lemma root_pow (x : ℝ) (l : Fin m) : root x l ^ m = unit x := by
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) l.isLt))
  rw [root,point,unit_pow,mul_div_cancel₀ _ hm,unit_add,unit_nat,mul_one]

lemma root_injective (x : ℝ) : Function.Injective (root (m := m) x) := by
  have aux (i j : Fin m) (h : i < j) : root x j ≠ root x i := by
    have hm : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
    have hl : 0 < point x j - point x i := by
      unfold point
      apply sub_pos.mpr
      exact div_lt_div_of_pos_right (add_lt_add_left (show (i.val:ℝ)<j.val by exact_mod_cast (show i.val < j.val from h)) x) hm
    have hu : point x j-point x i < 1 := by
      rw [point,point,← sub_div,div_lt_one hm]
      linarith only [show (j.val:ℝ)<m by exact_mod_cast j.isLt, Nat.cast_nonneg (α := ℝ) i.val]
    intro he
    apply unit_small hl hu
    rw [unit_sub]
    exact div_eq_one_iff_eq (unit_ne _ ) |>.mpr he
  intro i j he
  rcases lt_trichotomy i j with h|h|h
  · exact (aux _ _ h he.symm).elim
  · exact h
  · exact (aux _ _ h he).elim

lemma moments (x : ℝ) {k : ℕ} (hk : 0 < k) (hk' : k < m) :
    ∑ l : Fin m, root x l ^ k = 0 := by
  let q := unit ((k:ℝ)/m)
  have hm : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have hq : q ≠ 1 :=
    unit_small (by positivity) ((div_lt_one hm).mpr (by exact_mod_cast hk'))
  have hp : q^m = 1 := by unfold q; rw [unit_pow,mul_div_cancel₀ _ hm.ne',unit_nat]
  have hs : ∑ i ∈ range m, q^i = 0 := by
    have h := geom_sum_mul q m
    rw [hp,sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hq)
  have ht (l : Fin m) : root x l ^ k = unit ((k:ℝ)*x/m) * q^l.val := by
    unfold root point q
    rw [unit_pow,unit_pow,← unit_add]
    congr 1; ring
  simp_rw [ht]
  rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun j => q^j),hs,mul_zero]

lemma root_sum (hm : 0 < m) {w : ℂ} (h : w ≠ 1)
    (f : Fin m → ℂ) (hf : ∀ j, f j ^ m = w)
    (hs : ∀ k : ℕ, 0 < k → k < m → ∑ j, f j ^ k = 0) :
    ∑ j, 1/(1-f j) = (m:ℂ) / (1-w) := by
  apply (eq_div_iff (sub_ne_zero.mpr h.symm)).mpr
  have he (j : Fin m) :
      1/(1-f j) * (1-w) = ∑ k ∈ range m, f j ^ k := by
    have hn : f j ≠ 1 := by intro e; apply h; rw [← hf j,e,one_pow]
    rw [← hf j,← geom_sum_mul_neg,(mul_comm (∑ k ∈ range m, f j ^ k))]
    field_simp [sub_ne_zero.mpr hn.symm]
  rw [sum_mul]
  simp_rw [he]
  rw [sum_comm,sum_eq_single_of_mem 0 (mem_range.mpr hm)]
  · simp
  · intro k hk hk'
    exact hs k (Nat.pos_of_ne_zero hk') (mem_range.mp hk)

end WeightedHilbert.Sieve.Lift
