import WeightedHilbert.PencilSquare

/-!
# Soundness of the two signed elimination tests
-/
noncomputable section
namespace WeightedHilbert.Pencil

variable {k : ℕ} {a : Table}

/-- A positive test on the reduced block proves positivity on the original block. -/
theorem positive_step (h : Symm (k+1) a) (hp : 0 < (a k k).1)
    (ht : ∀ v : Fin k → ℂ, v ≠ 0 → 0 < value (reduceAt true a k) v)
    (u : Fin (k+1) → ℂ) (hu : u ≠ 0) : 0 < value a u := by
  have hp' : 0 < pivot a k := Int.cast_pos.mpr hp
  have he := (abs_le.mp (quadratic_err_le (restrict u) hp)).2
  have hs := square h true u
  simp only [shift, if_true, mul_neg, neg_mul] at hs
  apply (mul_pos_iff_of_pos_left hp').mp
  by_cases hv : restrict u = 0
  · have hl : u (Fin.last k) ≠ 0 := by
      intro hl
      apply hu
      funext i
      exact Fin.lastCases hl (fun j => congrFun hv j) i
    have hx : (pivot a k : ℂ) * u (Fin.last k) + row a (restrict u) ≠ 0 := by
      rw [hv]
      simpa [row] using mul_ne_zero (Complex.ofReal_ne_zero.mpr hp'.ne') hl
    have hz : value (reduceAt true a k) (restrict u) = 0 := by
      rw [hv]
      simp [value, quadratic]
    rw [hz] at hs
    linarith only [he, hs, Complex.normSq_pos.mpr hx]
  · have ht' := mul_pos hp' (ht _ hv)
    linarith only [he, hs, ht', Complex.normSq_nonneg
      ((pivot a k : ℂ) * u (Fin.last k) + row a (restrict u))]

/-- Lift a negative direction by choosing the last coordinate to cancel the square. -/
theorem negative_step (h : Symm (k+1) a) (hp : 0 < (a k k).1)
    (ht : ∃ v : Fin k → ℂ, value (reduceAt false a k) v < 0) :
    ∃ u : Fin (k+1) → ℂ, value a u < 0 := by
  obtain ⟨v,hv⟩ := ht
  have hp' : 0 < pivot a k := Int.cast_pos.mpr hp
  let z : ℂ := -row a v / (pivot a k : ℂ)
  let u : Fin (k+1) → ℂ := Fin.snoc (α := fun _ => ℂ) v z
  have hu : restrict u = v := funext fun i => Fin.snoc_castSucc (α := fun _ => ℂ) z v i
  have hl : u (Fin.last k) = z := Fin.snoc_last _ _
  have hz : (pivot a k : ℂ) * z + row a v = 0 := by
    unfold z
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp'.ne'), neg_add_cancel]
  have hs := square h false u
  rw [hu, hl, hz, Complex.normSq_zero] at hs
  simp only [shift, Bool.false_eq_true, if_false] at hs
  have he := (abs_le.mp (quadratic_err_le v hp)).1
  refine ⟨u, lt_of_mul_lt_mul_left ?_ hp'.le⟩
  linarith only [he, hs, mul_neg_of_pos_of_neg hp' hv]

theorem value_one (h : Symm 1 a) (u : Fin 1 → ℂ) :
    value a u = pivot a 0 * Complex.normSq (u 0) := by
  unfold value quadratic entries
  rw [Fin.sum_univ_one, Fin.sum_univ_one, h.diagonal 0,
    mul_comm (starRingEnd ℂ (u 0)), mul_assoc, ← Complex.normSq_eq_conj_mul_self,
    Complex.re_ofReal_mul, Complex.ofReal_re]
  rfl

theorem sound_positive (h : Symm (k+1) a) (ok : verify true a k = true) :
    ∀ u : Fin (k+1) → ℂ, u ≠ 0 → 0 < value a u := by
  induction k generalizing a with
  | zero =>
    have hp : 0 < (a 0 0).1 := by simpa [verify] using ok
    intro u hu
    rw [value_one h]
    apply mul_pos (show 0 < pivot a 0 from Int.cast_pos.mpr hp)
    apply Complex.normSq_pos.mpr
    intro hz
    apply hu
    funext i
    rw [show i = 0 by omega]
    exact hz
  | succ k ih =>
    rw [verify, Bool.and_eq_true] at ok
    exact positive_step h (of_decide_eq_true ok.1) (ih (h.reduce true) ok.2)

theorem sound_negative (h : Symm (k+1) a) (ok : verify false a k = true) :
    ∃ u : Fin (k+1) → ℂ, value a u < 0 := by
  induction k generalizing a with
  | zero =>
    have hp : (a 0 0).1 < 0 := by simpa [verify] using ok
    refine ⟨fun _ => 1, ?_⟩
    rw [value_one h, Complex.normSq_one, mul_one]
    unfold pivot
    exact_mod_cast hp
  | succ k ih =>
    rw [verify, Bool.and_eq_true] at ok
    exact negative_step h (of_decide_eq_true ok.1) (ih (h.reduce false) ok.2)

end WeightedHilbert.Pencil
