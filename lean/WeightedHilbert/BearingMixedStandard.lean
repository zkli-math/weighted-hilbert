import WeightedHilbert.BearingMixedAffine

/-!
# Summing the perturbations of the individual integrals

All comparisons carry their integrability assertions. This permits
the final identification with the logarithms of the exact profile.
-/
noncomputable section
open MeasureTheory Set Filter
namespace WeightedHilbert.Bearing.Mixed
variable {k : ℕ} {A : Row k} {a μ L b r l : ℝ} {i j : Fin k}

structure Close (f g : ℝ → ℝ) (E : ℝ) : Prop where
  first : Integrable f
  second : Integrable g
  bound : |(∫ t, f t) - ∫ t, g t| ≤ E

namespace Close
variable {f g f' g' : ℝ → ℝ} {E E' : ℝ}

lemma mono (h : Close f g E) (he : E ≤ E') : Close f g E' :=
  ⟨h.first,h.second,h.bound.trans he⟩

lemma congr (h : Close f g E) (hf : f' =ᵐ[volume] f) (hg : g' =ᵐ[volume] g) :
    Close f' g' E := by
  refine ⟨h.first.congr hf.symm,h.second.congr hg.symm,?_⟩
  rw [integral_congr_ae hf,integral_congr_ae hg]
  exact h.bound

lemma add (h : Close f g E) (h' : Close f' g' E') :
    Close (fun z => f z + f' z) (fun z => g z + g' z) (E+E') := by
  refine ⟨h.first.add h'.first,h.second.add h'.second,?_⟩
  rw [integral_add h.first h'.first,integral_add h.second h'.second,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h.bound h'.bound)

lemma sum {F G : Fin k → ℝ → ℝ} (h : ∀ l, Close (F l) (G l) E) :
    Close (fun z => ∑ l, F l z) (fun z => ∑ l, G l z) ((k:ℝ)*E) := by
  have hF (l : Fin k) (_ : l ∈ Finset.univ) := (h l).first
  have hG (l : Fin k) (_ : l ∈ Finset.univ) := (h l).second
  refine ⟨integrable_finset_sum _ hF,integrable_finset_sum _ hG,?_⟩
  rw [integral_finset_sum Finset.univ hF,integral_finset_sum Finset.univ hG,
    ← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans (Finset.sum_le_sum (fun l _ => (h l).bound))
  simp

lemma affine (h : Close f g E) (x y : ℝ) {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    Close (push x r f) (push y s g) E := by
  refine ⟨push_int _ hr h.first,push_int _ hs h.second,?_⟩
  rw [push_integral _ hr,push_integral _ hs]
  exact h.bound

lemma zero (he : 0 ≤ E) : Close (fun _ => 0) (fun _ => 0) E :=
  ⟨integrable_zero _ _ _,integrable_zero _ _ _,by simpa using he⟩

end Close

def standard (k : ℕ) : Row k where
  x := grid k
  h := 1
  left := 0
  right := (k:ℝ)+1
  err := 0

lemma standard_sound (hk : k = 42 ∨ k = 43) : Sound (standard k) := by
  refine ⟨hk,zero_lt_one,le_rfl,by norm_num [standard],?_,?_,?_,?_,?_,?_⟩
  · intro i; simp [standard,grid]
  · intro i
    simp only [standard,grid,add_sub_cancel_right]
    exact_mod_cast i.isLt
  · intro i j hij
    change i.val < j.val at hij
    have h : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hij
    simp only [standard,grid]
    linarith
  · intro i j hij
    have h : (i.val:ℝ)+1 = j.val := by exact_mod_cast hij
    simp only [standard,grid]
    linarith
  · intro i; simp [standard]
  · simp [standard]

lemma unit_gap (hij : i.val+1 = j.val) : gap (standard k) i j = 1 := by
  have h : (i.val:ℝ)+1 = j.val := by exact_mod_cast hij
  simp only [gap,standard,grid,div_one]
  linarith

lemma gap_lower (hA : Sound A) (hij : i < j) : 1 ≤ gap A i j :=
  (one_le_div hA.hp).mpr (hA.sep i j hij)

lemma gap_upper (hA : Sound A) (hij : i.val+1 = j.val) : gap A i j ≤ 2 :=
  (div_le_iff₀ hA.hp).mpr (hA.step i j hij)

lemma gap_difference (hA : Sound A) (i j : Fin k) :
    |gap A i j - gap (standard k) i j| ≤ 200000*A.err := by
  simp only [gap,standard,div_one]
  rw [div_sub' hA.hp.ne',abs_div,abs_of_pos hA.hp,div_le_iff₀ hA.hp]
  rw [abs_le]
  have hi := abs_le.mp (hA.grid i)
  have hj := abs_le.mp (hA.grid j)
  constructor <;> linarith

lemma standard_own (hc : Crossing a μ) (hk : k = 42 ∨ k = 43) (i : Fin k) :
    (standard k).own a i =ᵐ[volume]
      logPart (grid k) (Mixture.vector k a) 1 i := by
  filter_upwards [Regular.exact_visits (profile_pos hc hk) (profile_reflect hc hk) 0] with z hz
  rw [logPart,one_pow,← hz.2 i]
  rfl

lemma standard_angle (hc : Crossing a μ) (hk : k = 42 ∨ k = 43) (i j : Fin k) :
    angle ((standard k).x i) ((standard k).x j)
      ((standard k).own a i) ((standard k).own a j) = reference a i j := by
  unfold reference angle
  apply integral_congr_ae
  filter_upwards [standard_own hc hk i,standard_own hc hk j] with z hi hj
  rw [weighted,weighted,near,near,hi,hj]
  rfl

end WeightedHilbert.Bearing.Mixed
