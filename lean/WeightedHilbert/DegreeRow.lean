import WeightedHilbert.DegreeFold
import WeightedHilbert.DegreeTensor

/-!
# A row of the two finite systems

The stored parameter has the opposite sign, so that every coefficient
before the reduction to characteristic p is a nonnegative integer.
-/
noncomputable section
namespace WeightedHilbert.Degree.Radix
open Polynomial Finset

variable {ι : Type} [Fintype ι]

def row (d a z t u : ℕ) (g v : ι → ℕ) : ℕ[X] :=
  (C a * polynomial d z + polynomial d t) * polynomial d u +
    ∑ j, C (g j) * polynomial d (v j)

variable {d a z t u : ℕ} {g v : ι → ℕ}

lemma row_eval (hz : z < B^d) (ht : t < B^d) (hu : u < B^d) (hv : ∀ j, v j < B^d) :
    eval B (row d a z t u g v) = (a*z+t)*u + ∑ j, g j * v j := by
  rw [row, ← coe_evalRingHom, map_add,map_sum,map_mul,map_add,map_mul]
  simp only [map_mul,coe_evalRingHom,eval_C,polynomial_eval hz,polynomial_eval ht,
    polynomial_eval hu,polynomial_eval (hv _)]

lemma row_degrees (i : ℕ) (hi : 2*d ≤ i) : (row d a z t u g v).coeff i = 0 := by
  have hd : ¬i < d := by omega
  rw [row,coeff_add,coeff_mul,finset_sum_coeff]
  apply Nat.add_eq_zero.mpr
  constructor
  · refine Finset.sum_eq_zero fun ⟨j,k⟩ h => ?_
    have he : j+k = i := Finset.mem_antidiagonal.mp h
    simp only [coeff_add,coeff_C_mul,polynomial_coeff]
    split_ifs <;> omega
  · simp [polynomial_coeff,hd]

private lemma triple_le {m n r s : ℕ} (hm : m < 2^32) (hn : n < 2^32)
    (hr : r < 2^32) (hs : s < 2^32) :
    (m*n+r)*s ≤ 2^97 :=
  (Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul hm.le hn.le) hr.le) hs.le).trans (by decide)

lemma row_bound (hn : Fintype.card ι ≤ 44) (hd : d ≤ 2048)
    (ha : a < 2^32) (hg : ∀ j, g j < 2^32)
    (hz : good d 32 z = true) (ht : good d 32 t = true)
    (hu : good d 32 u = true) (hv : ∀ j, good d 32 (v j) = true)
    (i : ℕ) : (row d a z t u g v).coeff i < 2^112 := by
  by_cases hi : 2*d ≤ i
  · rw [row_degrees i hi]; decide
  rw [row,coeff_add,coeff_mul,finset_sum_coeff]
  have hq : i+1 ≤ 4096 := by omega
  have hl : ∀ x : ℕ × ℕ, (C a * polynomial d z + polynomial d t).coeff x.1 *
      (polynomial d u).coeff x.2 ≤ 2^97 := by
    intro x
    rw [coeff_add,coeff_C_mul]
    exact triple_le ha (polynomial_small (by decide) hz _)
      (polynomial_small (by decide) ht _) (polynomial_small (by decide) hu _)
  have hr : ∀ j, (C (g j) * polynomial d (v j)).coeff i ≤ 2^64 := by
    intro j
    rw [coeff_C_mul]
    exact (Nat.mul_le_mul (hg j).le (polynomial_small (by decide) (hv j) i).le).trans (by decide)
  have h₁ := sum_le_card_nsmul (antidiagonal i)
    (fun x => (C a * polynomial d z + polynomial d t).coeff x.1 * (polynomial d u).coeff x.2)
    (2^97) (fun x _ => hl x)
  have h₂ := sum_le_card_nsmul univ (fun j => (C (g j) * polynomial d (v j)).coeff i)
    (2^64) (fun j _ => hr j)
  simp only [Finset.Nat.card_antidiagonal,card_univ,smul_eq_mul] at h₁ h₂
  exact (Nat.add_le_add (h₁.trans (Nat.mul_le_mul_right _ hq))
    (h₂.trans (Nat.mul_le_mul_right _ hn))).trans_lt (by decide)


theorem row_sound {K : Type} [Field K] {p c : ℕ} [CharP K p] {y : K}
    (hy : y^d = (c:K)) (hp : p < 2^32) (hc : c < 2^32)
    (hn : Fintype.card ι ≤ 44) (hd : d ≤ 2048)
    (ha : a < 2^32) (hg : ∀ j, g j < 2^32)
    (hz : good d 32 z = true) (ht : good d 32 t = true)
    (hu : good d 32 u = true) (hv : ∀ j, good d 32 (v j) = true)
    (he : checkZero p c d ((a*z+t)*u + ∑ j, g j*v j) = true) :
    ((a:K)*aeval y (polynomial d z) + aeval y (polynomial d t)) * aeval y (polynomial d u) +
      ∑ j, (g j:K) * aeval y (polynomial d (v j)) = 0 := by
  have hr (x : ℕ) (hx : good d 32 x = true) : x < B^d := (of_decide_eq_true hx).1
  rw [← row_eval (hr _ hz) (hr _ ht) (hr _ hu) (fun j => hr _ (hv j))] at he
  have h := zero_sound hy hp hc row_degrees (row_bound hn hd ha hg hz ht hu hv) he
  simpa [row] using h

def red (p : ℕ) (a : ℤ) : ℕ := (a % (p:ℤ)).toNat

theorem red_lt {p : ℕ} (hp : 0 < p) (a : ℤ) : red p a < p := by
  have h : 0 < (p:ℤ) := by exact_mod_cast hp
  exact (Int.toNat_lt (Int.emod_nonneg _ h.ne')).mpr (Int.emod_lt_of_pos _ h)

theorem red_cast {p : ℕ} {K : Type*} [Field K] [CharP K p] (hp : 0 < p) (a : ℤ) :
    (red p a : K) = (a:K) := by
  have h : 0 < (p:ℤ) := by exact_mod_cast hp
  rw [red,← Int.cast_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ h.ne')]
  have he := congrArg (Int.cast : ℤ → K) (Int.emod_add_mul_ediv a p)
  simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,CharP.cast_eq_zero K p,
    zero_mul,add_zero] using he

def checkRow (p c d : ℕ) (s : ℤ) (z t : ℕ) (v : ι → ℕ) (b : Block ι) (i : ι) :=
  checkZero p c d ((red p (b.d i)*z + t)*v i + ∑ j, red p (-s * b.A i j)*v j)

theorem checked_block {K : Type} [Field K] {p c : ℕ} [CharP K p] {y : K}
    {s : ℤ} {b : Block ι}
    (hy : y^d = (c:K)) (hp₀ : 0 < p) (hp : p < 2^32) (hc : c < 2^32)
    (hn : Fintype.card ι ≤ 44) (hd : d ≤ 2048)
    (hz : good d 32 z = true) (ht : good d 32 t = true)
    (hv : ∀ j, good d 32 (v j) = true)
    (he : ∀ i, checkRow p c d s z t v b i = true) :
    b.Solves (s:K) (-aeval y (polynomial d t)) (aeval y (polynomial d z))
      (fun i => aeval y (polynomial d (v i))) := by
  intro i
  have h := row_sound hy hp hc hn hd (a := red p (b.d i)) (g := fun j => red p (-s*b.A i j))
    ((red_lt hp₀ _).trans hp) (fun j => (red_lt hp₀ _).trans hp)
    hz ht (hv i) hv (he i)
  simp only [red_cast hp₀,Int.cast_mul,Int.cast_neg, mul_assoc,neg_mul, Finset.sum_neg_distrib,
    ← Finset.mul_sum] at h
  rw [sub_neg_eq_add, mul_comm _ (b.d i:K)]
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, mul_add, mul_assoc] using h)

end WeightedHilbert.Degree.Radix

