import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Large integer arithmetic for the finite field witness

A nonnegative polynomial is encoded by its value at B = 2^160.
To certify the range of all digits at once we use a single mask.
All arithmetic in this calculation is on natural numbers.
-/
namespace WeightedHilbert.Degree.Radix

def B : ℕ := 2^160
def digit (x i : ℕ) := x / B^i % B

def mask (d k : ℕ) := (B^d-1)/(B-1) * (2^k-1)

def good (d k x : ℕ) : Bool :=
  decide (x < B^d ∧ x &&& mask d k = x)

variable {d i x : ℕ}

theorem bpos : 0 < B := by decide

def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f 0 + B * pack (fun j => f (j+1)) n

lemma pack_sum (f : ℕ → ℕ) (d : ℕ) :
    pack f d = ∑ i ∈ Finset.range d, f i*B^i := by
  induction d generalizing f with
  | zero => simp [pack]
  | succ d ih =>
    rw [pack, ih, Finset.mul_sum, Finset.sum_range_succ']
    simp only [pow_zero,mul_one]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

lemma pack_lt (f : ℕ → ℕ) (hf : ∀ i < d, f i < B) : pack f d < B^d := by
  induction d generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have ha := hf 0 (Nat.succ_pos _)
    have hb := ih (fun j => f (j+1)) (fun j hj => hf _ (Nat.succ_lt_succ hj))
    rw [pack,pow_succ']
    exact (Nat.add_lt_add_right ha _).trans_le
      (by rw [← Nat.mul_one B, Nat.mul_one,← mul_one_add]; exact Nat.mul_le_mul_left _ (by omega))

lemma digit_succ (x i : ℕ) : digit x (i+1) = digit (x/B) i := by
  rw [digit,digit,Nat.div_div_eq_div_mul,pow_succ']

lemma pack_digit (hx : x < B^d) : pack (digit x) d = x := by
  induction d generalizing x with
  | zero => simp at hx; simp [pack,hx]
  | succ n ih =>
    have hxn : x/B < B^n := by rw [Nat.div_lt_iff_lt_mul bpos]; rwa [pow_succ] at hx
    rw [pack, show (fun i => digit x (i+1)) = digit (x/B) from funext (digit_succ _),
      ih hxn, digit, pow_zero,Nat.div_one,Nat.mod_add_div]

lemma digit_pack (f : ℕ → ℕ) (hf : ∀ j < d, f j < B) (hi : i < d) :
    digit (pack f d) i = f i := by
  induction d generalizing f i with
  | zero => omega
  | succ n ih =>
    have ha := hf 0 (Nat.succ_pos _)
    cases i with
    | zero =>
      rw [pack,digit,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
    | succ i =>
      rw [digit_succ,pack,Nat.add_mul_div_left _ _ bpos,Nat.div_eq_of_lt ha,zero_add]
      exact ih _ (fun j hj => hf _ (Nat.succ_lt_succ hj)) (Nat.lt_of_succ_lt_succ hi)

lemma mask_pack (d k : ℕ) : mask d k = pack (fun _ => 2^k-1) d := by
  have h (n : ℕ) : B^n = 1 + pack (fun _ => 1) n * (B-1) := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      rw [pow_succ', ih,pack]
      calc
        _ = B + B * pack (fun _ => 1) n * (B-1) := by ring
        _ = _ := by rw [add_mul,one_mul,←add_assoc,Nat.add_sub_of_le bpos]
  have hb : 0 < B-1 := by decide
  have hg : (B^d-1)/(B-1) = pack (fun _ => 1) d :=
    Nat.div_eq_of_eq_mul_left hb (by rw [h,Nat.add_sub_cancel_left])
  rw [mask,hg,pack_sum,pack_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma digit_and (x y i : ℕ) :
    digit (x &&& y) i = digit x i &&& digit y i := by
  have h : (x &&& y) >>> (160*i) = (x >>> (160*i)) &&& (y >>> (160*i)) := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_shiftRight, Nat.testBit_and]
  simp only [digit,B, ← pow_mul, ← Nat.shiftRight_eq_div_pow,h,Nat.and_mod_two_pow]

lemma good_lt {k : ℕ} (hk : k ≤ 160) (hg : good d k x = true) (hi : i < d) :
    digit x i < 2^k := by
  have ha : 2^k-1 < B := by
    have hp : 0 < 2^k := by positivity
    exact (Nat.sub_lt hp (by decide)).trans_le (Nat.pow_le_pow_right (by decide) hk)
  have he := congrArg (fun v => digit v i) (of_decide_eq_true hg).2
  change digit (x &&& mask d k) i = digit x i at he
  rw [digit_and, mask_pack, digit_pack _ (fun _ _ => ha) hi,
      Nat.and_two_pow_sub_one_eq_mod] at he
  exact (Nat.mod_eq_iff_lt (by positivity)).mp he

end WeightedHilbert.Degree.Radix
