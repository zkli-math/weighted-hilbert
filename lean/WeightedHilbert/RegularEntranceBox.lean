import WeightedHilbert.BoxReal
import Arithmetic.RegularEntranceData
import WeightedHilbert.RegularEntranceResidual
import WeightedHilbert.RegularMomentGrid

/-!
# Enclosing both reflected moments

The cell enclosures are summed on the grid of Appendix C.1. The
zeroth and first moments then use the tail errors in secondary/README.md.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.RegularEntrance
open Regular RegularMoment

variable {n : ℕ} {m : Fin n → ℝ} {L R : ℕ → ℕ → Box} {bm : Array Box}

lemma total_contains {f : ℕ → Box} {g : ℕ → ℝ}
    (hf : ∀ k < n, (f k).Contains (g k)) :
    (total n f).Contains (∑ k ∈ Finset.range n, g k) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero]
    exact Box.contains_zero
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have he : total (n+1) f = total n f + f n := by
      simp only [total, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [he]
    exact (ih (fun i h => hf i (by omega))).add (hf n (by omega))

lemma total_fin {f : ℕ → Box} {g : Fin n → ℝ}
    (hf : ∀ i : Fin n, (f i.val).Contains (g i)) :
    (total n f).Contains (∑ i, g i) := by
  rw [Finset.sum_fin_eq_sum_range]
  apply total_contains
  intro i hi
  rw [dif_pos hi]
  exact hf ⟨i,hi⟩

lemma two : (2 : Box).Contains 2 := by simpa using Box.contains_nat 2

lemma point_contains (k : ℕ) : (pointBox k).Contains (point k) := by
  simpa [pointBox, point] using Box.contains_rat (edge k) 32 (by norm_num)

lemma massTotal_contains (hb : ∀ i : Fin n, bm[i.val]!.Contains (m i)) :
    (massTotal n bm).Contains (∑ j, m j) := total_fin hb

/-- Input from the cell computations in Appendix C.1. -/
structure Moments (m : Fin n → ℝ) (L R : ℕ → ℕ → Box) : Prop where
  lo : ∀ (i : Fin n) (k : ℕ), k < 608 →
    (L i.val k).Contains (left m i (point k) (point (k+1)))
  hi : ∀ (i : Fin n) (k : ℕ), k < 608 →
    (R i.val k).Contains (right m i (point k) (point (k+1)))

def partialZero (m : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∫ v in Ioo (0 : ℝ) (2^18), K m i v

def partialFirst (m : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∫ v in Ioo (0 : ℝ) (2^18), v * K m i v

private lemma first_int (hi : ∀ i, IntegrableOn (K m i) (Ioi 0)) (i : Fin n) :
    IntegrableOn (fun v => v*K m i v) (Ioo 0 (2^18)) := by
  refine Integrable.bdd_mul' (c := (2:ℝ)^18)
    ((hi i).mono_set Ioo_subset_Ioi_self) (by fun_prop) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun v hv => ?_
  rw [Real.norm_eq_abs, abs_of_pos hv.1]
  exact hv.2.le

lemma truncated_contains (hi : ∀ i, IntegrableOn (K m i) (Ioi 0))
    (h : Moments m L R) (i : Fin n) :
    (truncated L R i.val).zero.Contains (partialZero m i) ∧
    (truncated L R i.val).first.Contains (partialFirst m i) := by
  constructor
  · rw [partialZero, ← grid_sum ((hi i).mono_set Ioo_subset_Ioi_self)]
    apply total_contains
    intro k hk
    rw [← left_add_right (hi i) (point_nonneg k) (point_lt hk)]
    exact (h.lo i k hk).add (h.hi i k hk)
  · rw [partialFirst, ← grid_sum (first_int hi i)]
    apply total_contains
    intro k hk
    rw [← first_moment (hi i) (point_nonneg k) (point_lt hk)]
    exact ((point_contains k).mul (h.lo i k hk)).add
      ((point_contains (k+1)).mul (h.hi i k hk))

lemma contains_error {A B : Box} {x y z : ℝ} (hx : A.Contains x)
    (hy : B.Contains y) (he : |z-x| ≤ y) : (A+B.err).Contains z := by
  have h := hx.add (hy.err_of_abs (he.trans (le_abs_self y)))
  rwa [add_sub_cancel] at h

structure Covers (r : Numbers) (m : Fin n → ℝ) (i : Fin n) : Prop where
  B : r.B.Contains (moment m i)
  C : r.C.Contains (linear m i)
  T : r.T.Contains (cubic m i)

lemma values_cover (hm : ∀ i, 0 < m i) (href : ∀ i, m i.rev = m i)
    (hi : ∀ i, IntegrableOn (K m i) (Ioi 0)) (i : Fin n) {M a : Box}
    (hM : M.Contains (∑ j, m j)) (ha : a.Contains (m i)) {s t : Truncated}
    (hs : s.zero.Contains (partialZero m i) ∧ s.first.Contains (partialFirst m i))
    (ht : t.zero.Contains (partialZero m i.rev) ∧ t.first.Contains (partialFirst m i.rev)) :
    Covers (values M a s t) m i := by
  have hV : (0 : ℝ) < 2^18 := by positivity
  have hc : (Box.rat 2 (2^18)).Contains (2/(2^18)) := by
    convert Box.contains_rat 2 (2^18) (by norm_num) using 1
    norm_num
  have hd : (Box.rat 2 (3*(2^18)^3)).Contains (2/(3*(2^18)^3)) := by
    convert Box.contains_rat 2 (3*(2^18)^3) (by norm_num) using 1
    norm_num
  have he : (Box.rat 2 ((2^18)^2)).Contains (2/((2^18)^2)) := by
    convert Box.contains_rat 2 ((2^18)^2) (by norm_num) using 1
    norm_num
  constructor
  · refine contains_error ((hs.1.add ht.1).add (hc.mul ha)) ((hd.mul ha).mul hM) ?_
    have h := moment_tail hm href hi i hV
    rw [integral_add ((hi i).mono_set Ioo_subset_Ioi_self)
      ((hi i.rev).mono_set Ioo_subset_Ioi_self)] at h
    unfold partialZero
    convert h using 1 <;> ring_nf
  · refine contains_error (two.mul (ht.2.sub hs.2)) ((he.mul ha).mul hM) ?_
    have h := linear_tail hm href hi i hV
    have heq : (∫ v in Ioo (0 : ℝ) (2^18), diff m i v) =
        partialFirst m i.rev - partialFirst m i := by
      rw [partialFirst, partialFirst, ← integral_sub (first_int hi i.rev) (first_int hi i)]
      exact setIntegral_congr_fun measurableSet_Ioo fun v _ => mul_sub _ _ _
    rw [heq] at h
    refine h.trans ?_
    have hp := mul_pos (hm i) (mass_sum_pos hm i)
    norm_num
    linarith
  · have h : (Box.rat 20 3).Contains (20/3) := by
      simpa using Box.contains_rat 20 3 (by norm_num)
    exact (h.mul ha).mul hM

lemma ofFn_get {A : Type} [Inhabited A] (f : Fin n → A) (i : Fin n) :
    (Array.ofFn f)[i.val]! = f i := by simp [i.isLt]

theorem numbers_cover (hm : ∀ i, 0 < m i) (href : ∀ i, m i.rev = m i)
    (hi : ∀ i, IntegrableOn (K m i) (Ioi 0))
    (hb : ∀ i : Fin n, bm[i.val]!.Contains (m i)) (h : Moments m L R)
    (i : Fin n) : Covers (numbers n bm L R)[i.val]! m i := by
  simp only [numbers, ofFn_get]
  exact values_cover hm href hi i (massTotal_contains hb) (hb i)
    (truncated_contains hi h i) (truncated_contains hi h i.rev)

end WeightedHilbert.RegularEntrance
