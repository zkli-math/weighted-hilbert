import WeightedHilbert.Amplification

/-!
# The two ends of a progression

With radii one the occupied set is exactly the interval (0,n+1).
The exterior integral is the sum of the two terms in (3.6).
-/

noncomputable section
open MeasureTheory Set
namespace WeightedHilbert

theorem grid_strictMono (n : ℕ) : StrictMono (grid n) := by
  intro i j hij
  exact add_lt_add_right (by exact_mod_cast show i.val < j.val from hij) 1

theorem grid_admissible (n : ℕ) : Admissible (grid n) (fun _ => 1) := by
  refine ⟨fun _ => zero_lt_one, fun i j hne => ?_⟩
  have lin : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne lin with h | h
  · have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
    unfold grid
    exact (show (1 : ℝ) ≤ -((i.val+1 : ℝ) - (j.val+1 : ℝ)) by linarith).trans
      (neg_le_abs _)
  · have h' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
    unfold grid
    exact (show (1 : ℝ) ≤ (i.val+1 : ℝ) - (j.val+1 : ℝ) by linarith).trans
      (le_abs_self _)

theorem grid_nearest {n : ℕ} (hn : 2 ≤ n) : Nearest (grid n) (fun _ => 1) := by
  refine ⟨grid_admissible n, ?_⟩
  intro i
  by_cases hi : i.val = 0
  · refine ⟨⟨1,by omega⟩, by intro h; have := congrArg Fin.val h; simp [hi] at this, ?_⟩
    norm_num [grid,hi]
  · refine ⟨⟨i.val-1,by omega⟩, by intro h; have hh := congrArg Fin.val h; change i.val = i.val - 1 at hh; omega, ?_⟩
    simp only [grid, Nat.cast_sub (by omega : 1 ≤ i.val), Nat.cast_one]
    ring_nf
    simp

theorem grid_closed (n : ℕ) : ClosedGaps n (grid n) (fun _ => 1) := by
  intro i j h
  simp only [grid, ← h, Nat.cast_add, Nat.cast_one, max_self]
  ring

theorem grid_bounds {n : ℕ} (i : Fin n) : 0 < grid n i ∧ grid n i < n + (1:ℝ) := by
  unfold grid
  exact ⟨by positivity, by gcongr; exact i.isLt⟩

theorem occupied_grid {n : ℕ} (hn : 0 < n) :
    occupied (grid n) (fun _ => 1) = Ioo 0 ((n : ℝ) + 1) := by
  ext y
  constructor
  · rintro ⟨i, hi⟩
    have h : y-(i.val+1 : ℝ) < 1 ∧ -1 < y-(i.val+1 : ℝ) := (abs_lt.mp hi).symm
    have hi' : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    constructor <;> linarith [show 0 ≤ (i.val : ℝ) by positivity]
  · intro hy
    induction n with
    | zero => omega
    | succ k ih =>
      rcases hy with ⟨hy₁,hy₂⟩
      push_cast at hy₂
      by_cases h : (k : ℝ) < y
      · exact ⟨⟨k,Nat.lt_succ_self _⟩, abs_lt.mpr ⟨by simp [grid]; linarith,
          by simp [grid]; linarith⟩⟩
      have hk : 0 < k := Nat.pos_of_ne_zero fun he => by simp [he,hy₁] at h
      obtain ⟨j,hj⟩ := ih hk ⟨hy₁, by linarith⟩
      exact ⟨j.castSucc,hj⟩

theorem spanLength_grid {n : ℕ} (hn : 0 < n) :
    spanLength (grid n) (fun _ => 1) = (n : ℝ) + 1 := by
  rw [spanLength, occupied_grid hn, Real.volume_real_Ioo, sub_zero,
    max_eq_left (by positivity)]

theorem exterior_grid {n : ℕ} (hn : 0 < n) (u : Fin n → ℂ) :
    exterior (grid n) (fun _ => 1) (mass u) = diag n u := by
  rw [exterior_two_tails (grid_admissible n) (occupied_grid hn)
    (fun i => (grid_bounds i).1) (fun i => (grid_bounds i).2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [grid, endWeight, sub_zero, add_sub_add_right_eq_sub]
  ring

@[simp] theorem model_zero (n : ℕ) (a : ℝ) : model n a 0 = 0 := by
  simp [model, diag]

theorem Strong.modelBound {a c : ℝ} (h : Strong a c) (n : ℕ) : ModelBound n a c := by
  intro u
  rcases eq_or_ne n 0 with hn|hn
  · subst n
    simp [model, H, cForm, diag]
  · have h₁ := h _ _ (grid_admissible n) u
    rw [spanLength_grid (Nat.pos_of_ne_zero hn), exterior_grid (Nat.pos_of_ne_zero hn),
      W, weight] at h₁
    simp only [div_one] at h₁
    unfold model
    linarith [le_abs_self (H (grid n) u)]

theorem Strong.twoBound {a c : ℝ} (h : Strong a c) : TwoBound a c :=
  ⟨h.modelBound _, h.modelBound _⟩

end WeightedHilbert
