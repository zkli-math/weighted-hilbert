import WeightedHilbert.StringsEntry
import WeightedHilbert.StringsRepeat
import WeightedHilbert.StoppingBound
import WeightedHilbert.Progression

/-!
# The terminal allowance on unit strings

Section 10. On unit gaps there is no change of the exponents. The
estimate at the next gap is made at the very same argument of the
continuation function. This lets us retain the final term exactly.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Reserve
open Strings Stopping

variable {n : ℕ} {r l : Fin n → Ray} {D c : ℝ} {E : Ends}

lemma slide_one {s t tb : Ray} (hs : Slide s t tb 1 1) {y : ℝ}
    (hy : y ∈ Ioc (0 : ℝ) (1/2)) : B t tb y 1 ≤ s.P y := by
  have hlt : y < 1 := by linarith [hy.2]
  have hw : w 1 y = y := by simp [w]
  obtain ⟨z,hz,h⟩ := hs y ⟨hy.1,hlt⟩ (hw.symm ▸ hy.2)
  have he : z = y := le_antisymm hz.2 (hw ▸ hz.1)
  rw [he,one_mul] at h
  exact (mul_le_mul_iff_right₀ (sub_pos.mpr hlt)).mp h

/-- The unit specializations needed in one direction. -/
structure Along (D : ℝ) (r l : Fin n → Ray) : Prop where
  last : ∀ i : Fin n, i.val + 1 = n →
    A (r i) 1 + D ≤ (r i).T ∧ ∀ v ∈ Icc (0 : ℝ) 1, (r i).P v = D
  next : ∀ i j : Fin n, i.val+1 = j.val →
    First (r i) (r j) (l j) 1 1 ∧
      ∀ v ∈ Ioc (0 : ℝ) (1/2), B (r j) (l j) v 1 ≤ (r i).P v

lemma along_last {s : Ray} (he : Common E D) (ho : Outward E 0 s) :
    A s 1 + D ≤ s.T ∧ ∀ v ∈ Icc (0 : ℝ) 1, s.P v = D := by
  refine ⟨?_,fun v hv => (ho.profile _ hv).trans (he.Z0 v hv)⟩
  have h := ho.reserve
  rw [he.M0] at h
  linarith

lemma unit_internal {i j : Fin n} (hij : i.val+1 = j.val) : Internal 0 0 0 i j 1 1 :=
  ⟨⟨rho_lt_one.le,le_rfl⟩,⟨rho_lt_one.le,le_rfl⟩,Or.inl rfl,
    fun h => by omega,fun _ _ => rfl,fun _ _ => rfl⟩

lemma along_right (he : Common E D) (ht : TableRows E c 0 0 0 r l) : Along D r l := by
  refine ⟨fun i hi => along_last he (ht.right i hi).1, ?_⟩
  intro i j hij
  obtain ⟨hf,hs,_⟩ := ht.next i j hij 1 1 (unit_internal hij)
  exact ⟨hf,fun _ h => slide_one hs h⟩

lemma along_left (he : Common E D) (ht : TableRows E c 0 0 0 r l) :
    Along D (fun i => l i.rev) (fun i => r i.rev) := by
  refine ⟨fun i hi => along_last he (ht.left i.rev (by rw [Fin.val_rev]; omega)).1, ?_⟩
  intro i j hij
  have h : j.rev.val+1 = i.rev.val := by rw [Fin.val_rev,Fin.val_rev]; omega
  obtain ⟨_,_,hf,hs⟩ := ht.next _ _ h 1 1 (unit_internal h)
  exact ⟨hf,fun _ h' => slide_one hs h'⟩

/-- Switching from the distance ratio to the distance exposes the next
denominator. -/
lemma B_distance (s sb : Ray) {d : ℝ} (hd : 0 < d) :
    B s sb (1/d) 1 / d =
      J s sb (1/d) 1 / d^2 + s.P (1/(d+1)) / (d+1) := by
  rw [B, show 1/d/(1+1/d)=1/(d+1) by field_simp,
    show 1/(1+1/d)=d/(d+1) by field_simp]
  field_simp

/-- A unit progression may be viewed from any point to its left.
The last unused term is D/L where L is the distance one step past the end. -/
theorem along_suffix (h : Along D r l) (d : Fin n → ℝ) (L : ℝ)
    (hd : ∀ i j : Fin n, i.val + 1 = j.val → d j = d i + 1)
    (hL : ∀ i : Fin n, i.val+1 = n → L = d i + 1)
    (i : Fin n) (hi : 1 ≤ d i) :
    suffix (fun j => J (r j) (l j) (1/d j) 1 / (d j)^2) i.val + D/L ≤
      B (r i) (l i) (1/d i) 1 / d i := by
  have hp : 0 < d i := by linarith
  have hv : 1/(d i+1) ∈ Ioc (0:ℝ) (1/2) :=
    ⟨by positivity,(div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))⟩
  rw [suffix_step, add_assoc, B_distance _ _ hp]
  apply add_le_add_left
  by_cases hn : i.val+1 < n
  · let j : Fin n := ⟨i.val+1,hn⟩
    have hstep := hd i j rfl
    have hj := along_suffix h d L hd hL j (by rw [hstep]; linarith)
    rw [hstep] at hj
    exact hj.trans (div_le_div_of_nonneg_right ((h.next i j rfl).2 _ hv) (by positivity))
  · have hend : i.val+1=n := by omega
    rw [hend, suffix_end, zero_add, (h.last i hend).2 _ ⟨hv.1.le,by linarith [hv.2]⟩, hL i hend]
termination_by n - i.val
decreasing_by omega

lemma passing_one (s sb : Ray) (d : ℝ) :
    passing s sb (1/d) 1 1 / d = J s sb (1/d) 1 / d^2 := by
  have he : passing s sb (1/d) 1 1 = 1/d * J s sb (1/d) 1 := by
    simp [passing, J, forward, backward, k, ell]
  rw [he, div_mul_eq_mul_div, one_mul, div_div, sq]

lemma right_unit {x : Fin n → ℝ} (h : Along D r l)
    (hx : ∀ i j : Fin n, i.val+1=j.val → x j = x i + 1)
    (hend : ∀ i j : Fin n, i.val+1=n → x i - x j + 1 = (n:ℝ) - j.val) (j : Fin n) :
    A (r j) 1 + rightSum x (fun _ => 1) r l (fun _ => 1) (fun _ => 1) j +
      D / ((n:ℝ)-j.val) ≤ (r j).T := by
  rw [rightSum_suffix, add_assoc]
  by_cases hn : j.val+1 < n
  · let i : Fin n := ⟨j.val+1,hn⟩
    let d := fun t => x t - x j
    have hi : d i = 1 := by simp [d, hx j i rfl]
    have hstep : ∀ t u : Fin n, t.val + 1 = u.val → d u = d t + 1 := by
      intro t u htu
      rw [show d u = x u - x j from rfl, hx t u htu]
      unfold d
      ring
    have he (t : Fin n) (ht : t.val+1=n) : (n:ℝ)-j.val = d t + 1 := (hend t j ht).symm
    have hs := along_suffix h d ((n:ℝ)-j.val) hstep he i hi.ge
    rw [hi, div_one, div_one] at hs
    have hf := (h.next j i rfl).1
    rw [First,one_mul] at hf
    unfold spatial
    simp only [passing_one]
    exact (add_le_add_left hs _).trans hf
  · have he : j.val+1=n := by omega
    have hv : (n : ℝ)-j.val = 1 := by simpa using (hend j j he).symm
    rw [he,suffix_end,zero_add,hv,div_one]
    exact (h.last j he).1

theorem terminal (he : Common E D) (ht : TableRows E c 0 0 0 r l) (j : Fin n) :
    (∫ y, siteCharge (grid n) (fun _ => 1) r l (fun _ => 1) (fun _ => 1) j y /
        (y - grid n j)^2) ≤ 2 * Real.pi * c - D * endWeight n j := by
  have h1 : (1:ℝ) ∈ Icc ρ 1 := ⟨rho_lt_one.le,le_rfl⟩
  have hr := right_unit (x := grid n) (along_right he ht)
    (fun i t hit => by simp [grid,← hit])
    (fun i t hi => by simp only [grid, ← hi, Nat.cast_add, Nat.cast_one]; ring) j
  have hv (i : Fin n) : (i.rev.val : ℝ) = (n:ℝ)-(i.val+1) := by
    rw [Fin.val_rev, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hl := right_unit (x := fun i => -grid n i.rev) (along_left he ht)
    (fun i t hit => by simp only [grid, hv, ← hit, Nat.cast_add, Nat.cast_one]; ring)
    (fun i t hi => by simp only [grid, hv, ← hi, Nat.cast_add, Nat.cast_one]; ring) j.rev
  rw [Fin.rev_rev, hv j, show (n:ℝ) - ((n:ℝ) - (j.val+1)) = j.val+1 by ring] at hl
  rw [(cost_integral (grid_strictMono n) (grid_admissible n).pos
    (fun i => ht.goodR i 1 h1) (fun i => ht.goodL i 1 h1) j).2, div_one, endWeight]
  rw [mul_add, ← mul_div_assoc, ← mul_div_assoc, mul_one]
  linarith only [hr,hl,ht.budget j]

end WeightedHilbert.Reserve
