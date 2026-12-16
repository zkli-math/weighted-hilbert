import Arithmetic.TabIntegralAData
import WeightedHilbert.TabIntegralStep

/-! A rigorous upper bound on the negative exponential by integer table lookup. -/
noncomputable section
open Real
namespace WeightedHilbert.Tab.IntCheck

def ExpBound (x u : ℕ) : Prop := exp (-height x) ≤ point u E

lemma E_pos : 0 < E := by decide
lemma unitExp_lt : unitExp < E := by decide +kernel

lemma unitExp_bound : ExpBound 1 unitExp := by
  have hn := N_pos
  have he := E_pos
  have hh := add_one_le_exp (height 1)
  have hp := point_nonneg 1 N
  unfold ExpBound
  rw [exp_neg, ← one_div]
  apply le_trans (one_div_le_one_div_of_le
    (by unfold height; positivity : 0 < height 1 + 1) hh)
  apply point_ceil _ E_pos (by positivity)
  unfold height point
  push_cast
  field_simp
  ring

variable {x y u v : ℕ}

lemma expBound_top (x : ℕ) : ExpBound x E := by
  unfold ExpBound
  have he : point E E = 1 := div_self (Nat.cast_ne_zero.mpr E_pos.ne')
  rw [he]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (point_nonneg _ _))

lemma ExpBound.mono (h : ExpBound x u) (hxy : x ≤ y) : ExpBound y u := by
  apply le_trans _ h
  rw [exp_le_exp, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hxy) (by positivity)

lemma ExpBound.mul (hx : ExpBound x u) (hy : ExpBound y v) :
    ExpBound (x+y) (mulExp u v) := by
  have he : height (x+y) = height x + height y := (point_add _ _ _).symm
  unfold ExpBound
  rw [he, neg_add, exp_add]
  apply (mul_le_mul hx hy (exp_pos _).le (point_nonneg _ _)).trans
  apply point_ceil _ E_pos E_pos
  unfold point
  have h := E_pos
  push_cast
  field_simp

lemma ExpBound.double (hx : ExpBound x u) (k : ℕ) :
    ExpBound (x*2^k) (doubleExp u k) := by
  induction k with
  | zero => simpa [doubleExp] using hx
  | succ k ih =>
    rw [doubleExp, pow_succ, ← mul_assoc, mul_two]
    exact ih.mul ih

lemma entries_length (u k : ℕ) : (expEntries u k).length = 2^k := by
  induction k with
  | zero => simp [expEntries]
  | succ k ih => simp [expEntries, ih, pow_succ, mul_two]

lemma ExpBound.entry (hx : ExpBound x u) (k i : ℕ) (hi : i < 2^k) :
    ∃ v, (expEntries u k)[i]? = some v ∧ ExpBound (x*i) v := by
  induction k generalizing i with
  | zero =>
    have h : i = 0 := by simpa using hi
    exact ⟨E, by simp [expEntries,h], expBound_top _⟩
  | succ k ih =>
    rw [expEntries]
    rcases lt_or_ge i (2^k) with h | h
    · rw [List.getElem?_append_left (by simpa [entries_length] using h)]
      exact ih i h
    · rw [pow_succ] at hi
      obtain ⟨v,hv,hv'⟩ := ih (i-2^k) (by omega)
      rw [List.getElem?_append_right (by simpa [entries_length] using h),
        entries_length, List.getElem?_map, hv]
      refine ⟨_,rfl,?_⟩
      simpa only [← Nat.left_distrib, Nat.sub_add_cancel h] using (hv'.mul (hx.double k))

lemma ExpBound.product (hx : ExpBound x u) (w k i : ℕ) :
    ExpBound (x*i) (productExp w (expTables w k u) i) := by
  induction k generalizing u x i with
  | zero => exact expBound_top _
  | succ k ih =>
    obtain ⟨v,hv,hv'⟩ := hx.entry w (i % 2^w) (Nat.mod_lt _ (by positivity))
    rw [expTables, productExp, List.getElem?_toArray, hv]
    have ht := hv'.mul (ih (hx.double w) (i / 2^w))
    simpa only [Nat.mul_assoc, ← Nat.left_distrib, Nat.mod_add_div] using ht

lemma expUpper_bound (hx : 0 < x) : ExpBound x (expUpper x) := by
  have h : ExpBound x (productExp 16 tables x) := by
    simpa only [one_mul, tables] using unitExp_bound.product 16 6 x
  unfold expUpper
  rcases le_total unitExp (productExp 16 tables x) with h' | h'
  · rw [min_eq_left h']
    exact unitExp_bound.mono hx
  · rw [min_eq_right h']
    exact h

lemma expUpper_lt (x : ℕ) : expUpper x < E :=
  lt_of_le_of_lt (min_le_left _ _) unitExp_lt

end WeightedHilbert.Tab.IntCheck
