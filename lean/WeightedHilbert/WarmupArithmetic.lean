import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer certificates for the logarithms in Appendix B

We compare 1+n/d to a lower bound on exp(z/D). Divide the exponent by 64,
use the first 17 Taylor terms with a common denominator, then raise to
the power 64. The check for each logarithm uses only natural numbers.
-/
noncomputable section
open Real
namespace WeightedHilbert.Warmup

/-- One unit in the finite sums represents 10⁻¹². -/
def D : ℕ := 1000000000000

def scaled (z : ℕ) : ℝ := z / (D : ℝ)

lemma D_pos : 0 < (D : ℝ) := by norm_num [D]

lemma scaled_nonneg (z : ℕ) : 0 ≤ scaled z := by
  unfold scaled
  positivity

lemma scaled_add (a b : ℕ) : scaled (a+b) = scaled a + scaled b := by
  simp only [scaled, Nat.cast_add, add_div]

lemma scaled_mono {a b : ℕ} (h : a ≤ b) : scaled a ≤ scaled b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) D_pos.le

def roundUp (z n d : ℕ) : ℕ := (z*n)/d + 1

lemma roundUp_bound (z n : ℕ) {d : ℕ} (hd : 0 < d) :
    scaled z * ((n:ℝ)/d) ≤ scaled (roundUp z n d) := by
  have h : z*n ≤ roundUp z n d * d := by
    rw [roundUp, Nat.add_one_mul]
    exact (Nat.lt_div_mul_add hd).le
  have hh : (z : ℝ) * n ≤ (roundUp z n d : ℝ) * d := by exact_mod_cast h
  have hp := D_pos
  unfold scaled
  field_simp
  rwa [mul_comm (d:ℝ)]

def expPart (b z : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1) * b * expPart b z n + z^(n+1)

def expDen (b n : ℕ) : ℕ := b^n * n.factorial

lemma expDen_pos {b : ℕ} (hb : 0 < b) (n : ℕ) : 0 < expDen b n :=
  Nat.mul_pos (pow_pos hb n) n.factorial_pos

lemma expPart_eq {b : ℕ} (hb : 0 < b) (z n : ℕ) :
    (expPart b z n : ℝ) / (expDen b n : ℝ) =
      ∑ i ∈ Finset.range (n+1), ((z:ℝ)/b)^i / i.factorial := by
  induction n with
  | zero => simp [expPart, expDen]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, expPart, Nat.cast_add, add_div]
    congr 1
    · unfold expDen
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      have hf := n.factorial_pos
      field_simp
    · unfold expDen
      push_cast
      rw [div_pow, div_div]

lemma expPart_le {b : ℕ} (hb : 0 < b) (z n : ℕ) :
    (expPart b z n : ℝ) / (expDen b n : ℝ) ≤ exp ((z:ℝ)/b) := by
  rw [expPart_eq hb]
  exact Real.sum_le_exp_of_nonneg (by positivity) _

def logOK (n d z : ℕ) : Bool :=
  decide ((d+n) * (expDen (64*D) 16)^64 ≤ d * (expPart (64*D) z 16)^64)

lemma logOK_bound {n d z : ℕ} (hd : 0 < d) (h : logOK n d z = true) :
    log (1 + (n:ℝ)/d) ≤ scaled z := by
  have hb : 0 < 64 * D := by decide
  have ht := expDen_pos hb 16
  have h₀ : ((d:ℝ)+n) * (expDen (64*D) 16 : ℝ)^64 ≤ d * (expPart (64*D) z 16 : ℝ)^64 := by
    unfold logOK at h
    exact_mod_cast (of_decide_eq_true h)
  rw [Real.log_le_iff_le_exp (by positivity)]
  have hh := pow_le_pow_left₀ (by positivity) (expPart_le hb z 16) 64
  rw [div_pow, ← Real.exp_nat_mul] at hh
  have he : (64:ℕ) * ((z:ℝ)/(↑(64*D : ℕ))) = scaled z := by
    unfold scaled
    push_cast
    have hp := D_pos
    field_simp
  rw [he] at hh
  refine le_trans ?_ hh
  rw [add_div' _ _ _ (by positivity : (d:ℝ) ≠ 0)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rwa [one_mul, mul_comm _ (d:ℝ)]

end WeightedHilbert.Warmup
