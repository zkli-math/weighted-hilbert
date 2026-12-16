import Arithmetic.RegularMomentChecked
import WeightedHilbert.BoxFast

/-!
# Soundness of the checked fixed-point operations

The proof concerns the computed endpoints whenever every required domain
test has passed. No numerical approximation is an axiom.
-/
noncomputable section
namespace WeightedHilbert.RegularMoment.Checked

def Sound (X : Checked) (x : ℝ) := X.ok = true → X.box.Contains x

variable {X Y : Checked} {x y : ℝ}

theorem of_contains {A : Box} (h : A.Contains x) : (wrap A).Sound x := fun _ => h

theorem sound_zero : (0 : Checked).Sound 0 := fun _ => Box.contains_zero

theorem sound_one : (1 : Checked).Sound 1 := fun _ => Box.contains_one

theorem sound_two : (2 : Checked).Sound 2 := by
  intro _
  exact_mod_cast Box.contains_nat 2

theorem sound_three : (3 : Checked).Sound 3 := by
  intro _
  exact_mod_cast Box.contains_nat 3

theorem sound_six : (6 : Checked).Sound 6 := by
  intro _
  exact_mod_cast Box.contains_nat 6

theorem Sound.add (hx : X.Sound x) (hy : Y.Sound y) : (X + Y).Sound (x + y) := by
  intro h
  change (X.ok && Y.ok) = true at h
  rw [Bool.and_eq_true] at h
  exact (hx h.1).add (hy h.2)

theorem Sound.neg (hx : X.Sound x) : (-X).Sound (-x) :=
  fun h => (hx h).neg

theorem Sound.sub (hx : X.Sound x) (hy : Y.Sound y) : (X - Y).Sound (x - y) := by
  intro h
  change (X.ok && Y.ok) = true at h
  rw [Bool.and_eq_true] at h
  exact (hx h.1).sub (hy h.2)

theorem Sound.mul (hx : X.Sound x) (hy : Y.Sound y) : (X * Y).Sound (x * y) := by
  intro h
  change (X.ok && Y.ok) = true at h
  rw [Bool.and_eq_true] at h
  exact (hx h.1).mul (hy h.2)

theorem Sound.inv (hx : X.Sound x) : X⁻¹.Sound x⁻¹ := by
  intro h
  change (X.ok && decide (X.box.hi < 0 ∨ 0 < X.box.lo)) = true at h
  rw [Bool.and_eq_true] at h
  exact (hx h.1).inv (of_decide_eq_true h.2)

theorem Sound.div (hx : X.Sound x) (hy : Y.Sound y) : (X / Y).Sound (x / y) := by
  intro h
  change (X.ok && Y.ok && decide (Y.box.hi < 0 ∨ 0 < Y.box.lo)) = true at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact (hx h.1.1).div (hy h.1.2) (of_decide_eq_true h.2)

theorem Sound.pow (hx : X.Sound x) (k : ℕ) : (X^k).Sound (x^k) :=
  fun h => (hx h).pow k

theorem Sound.log (hx : X.Sound x) : X.log.Sound (Real.log x) := by
  intro h
  change (X.ok && decide (0 < X.box.lo)) = true at h
  rw [Bool.and_eq_true] at h
  exact (hx h.1).shortLog (of_decide_eq_true h.2)

/-- Enclose a finite sum using only the entries below the indicated length. -/
theorem total_sound (f : ℕ → Checked) {n : ℕ} (g : Fin n → ℝ)
    (h : ∀ i : Fin n, (f i).Sound (g i)) : (total f n).Sound (∑ i, g i) := by
  induction n with
  | zero =>
    rw [total]
    simpa using sound_zero
  | succ n ih =>
    rw [total, Fin.sum_univ_castSucc]
    exact (ih (fun i => g i.castSucc) (fun i => h i.castSucc)).add (h (Fin.last n))

theorem Sound.lo (h : X.Sound x) : X.Sound (Box.val X.box.lo) :=
  fun he => ⟨le_rfl,(h he).1.trans (h he).2⟩

theorem Sound.hi (h : X.Sound x) : X.Sound (Box.val X.box.hi) :=
  fun he => ⟨(h he).1.trans (h he).2,le_rfl⟩

end WeightedHilbert.RegularMoment.Checked
