import WeightedHilbert.BearingFillScalar

/-!
# The phase contribution of the ideal intervals

The shift in the model is evaluated at the integer grid. Both distances
to the endpoints are bounded below by h. The grid and extent bounds thus
control the change of each logarithm when we use the actual positions.
-/
noncomputable section
namespace WeightedHilbert.Bearing.Fill
open Profile Finset
open scoped Classical

variable {a μ : ℝ} {l n : ℕ} {B : Row l}
    {b x : Fin n → ℝ} {s : Finset (Block b)} {T : Block b}

lemma log_change {u v h e : ℝ} (hh : 0 < h) (hu : h ≤ u) (hv : h ≤ v)
    (he : 0 ≤ e) (hd : |u-v| ≤ e*h) : |Real.log u - Real.log v| ≤ e := by
  have hu' := hh.trans_le hu
  have hv' := hh.trans_le hv
  obtain ⟨h₁,h₂⟩ := abs_sub_le_iff.mp hd
  apply abs_sub_le_iff.mpr
  constructor
  · rw [← Real.log_div hu'.ne' hv'.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hu' hv')).trans
    rw [sub_le_iff_le_add, div_le_iff₀ hv']
    linarith only [h₁,mul_le_mul_of_nonneg_left hv he]
  · rw [← Real.log_div hv'.ne' hu'.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hv' hu')).trans
    rw [sub_le_iff_le_add, div_le_iff₀ hu']
    linarith only [h₂,mul_le_mul_of_nonneg_left hu he]

lemma twist_model (hB : Sound B) (i : Fin l) :
    |B.twist (B.x i) - Real.log (((i.val:ℝ)+1)/((l:ℝ)-i.val))| ≤
      300000 * B.err := by
  have hl : B.h ≤ B.x i-B.left := by linarith only [hB.lo i]
  have hr : B.h ≤ B.right-B.x i := by linarith only [hB.hi i]
  have hv : (i.val:ℝ)+1 ≤ l := by exact_mod_cast i.isLt
  have hml : B.h ≤ B.h*((i.val:ℝ)+1) :=
    le_mul_of_one_le_right hB.hp.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hmr : B.h ≤ B.h*((l:ℝ)-i.val) :=
    le_mul_of_one_le_right hB.hp.le (by linarith only [hv])
  have hg := abs_le.mp (hB.grid i)
  unfold grid at hg
  have ht := abs_le.mp hB.extent
  have hn := hB.nn
  have h₁ := log_change hB.hp hl hml (show 0 ≤ 100000*B.err by positivity)
    (abs_le.mpr ⟨by linarith only [hg],by linarith only [hg]⟩)
  have h₂ := log_change hB.hp hr hmr (show 0 ≤ 200000*B.err by positivity)
    (abs_le.mpr ⟨by linarith only [hg,ht],by linarith only [hg,ht]⟩)
  rw [Row.twist, ← mul_div_mul_left ((i.val:ℝ)+1) ((l:ℝ)-i.val) hB.hp.ne',
    Real.log_div (hB.hp.trans_le hl).ne' (hB.hp.trans_le hr).ne',
    Real.log_div (hB.hp.trans_le hml).ne' (hB.hp.trans_le hmr).ne']
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂]

lemma shift_site (hc : Crossing a μ) (hB : Sound B) (i : Fin l) :
    |D a * B.twist (B.x i) + 2*Real.pi*shift a i| ≤ 300000 * D a * B.err := by
  have he : D a * B.twist (B.x i) + 2*Real.pi*shift a i =
      D a * (B.twist (B.x i) - Real.log (((i.val:ℝ)+1)/((l:ℝ)-i.val))) := by
    unfold D shift
    ring
  rw [he,abs_mul,abs_of_pos (D_pos hc)]
  exact (mul_le_mul_of_nonneg_left (twist_model hB i) (D_pos hc).le).trans_eq (by ring)

lemma shift_pair (hc : Crossing a μ) (hB : Sound B) (i j : Fin l) :
    |D a * (B.twist (B.x j) - B.twist (B.x i)) -
      2*Real.pi*(shift a i - shift a j)| ≤ 600000 * D a * B.err := by
  have h₁ := abs_le.mp (shift_site hc hB i)
  have h₂ := abs_le.mp (shift_site hc hB j)
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂]

def rotation (x : Fin n → ℝ) (s : Finset (Block b)) (T : Block b) (p q : ℝ) :=
  ∑ A ∈ s.erase T, if 2*(row x A).h ≤ dist (row x A) (row x T)
    then (row x A).rotate p q else 0

lemma rotation_eq (h : Layout x b s) (ht : T ∈ s) (i j : Fin T.len) :
    uncovered x s T (logView ((row x T).x i) ((row x T).x j)) =
      ((row x T).twist ((row x T).x j) - (row x T).twist ((row x T).x i)) -
      rotation x s T ((row x T).x i) ((row x T).x j) := by
  have hB := h.regular T ht
  have hi := site_interior hB i
  have hj := site_interior hB j
  have hz := log_rotation (A := row x T) ⟨hi.1.ne',hi.2.ne⟩ ⟨hj.1.ne',hj.2.ne⟩
  rw [Row.rotate] at hz
  rw [uncovered,rotation,← Finset.sum_filter]
  congr 1
  · linarith only [hz]
  · refine sum_congr rfl fun A he => ?_
    obtain ⟨hne,ha⟩ := mem_erase.mp (mem_filter.mp he).1
    have hap := h.disjoint A ha T ht hne
    exact log_rotation (endpoints_ne (h.regular A ha) hB hap i)
      (endpoints_ne (h.regular A ha) hB hap j)

lemma rotation_shift (hc : Crossing a μ) (h : Layout x b s) (ht : T ∈ s)
    (i j : Fin T.len) (hij : i.val+1 = j.val) :
    |D a * rotation x s T ((row x T).x i) ((row x T).x j) -
      2*Real.pi*(shift a i - shift a j)| ≤
      600000 * D a * (row x T).err + 2 * (hole x s T a i + hole x s T a j) := by
  have hB := h.regular T ht
  have hi := site_interior hB i
  have hj := site_interior hB j
  have hpq : (row x T).x i < (row x T).x j :=
    sub_pos.mp (hB.hp.trans_le (hB.sep i j (show i.val < j.val by omega)))
  obtain ⟨hn,hu⟩ := log_bounds h ht hi.1 hpq hj.2
  have hn₁ := uncovered_nn h ht (reciprocal_potential hi.1 hi.2)
  have hn₂ := uncovered_nn h ht (reciprocal_potential hj.1 hj.2)
  have hb := hu.trans (mul_le_mul_of_nonneg_right (hB.step i j hij) (add_nonneg hn₁ hn₂))
  rw [rotation_eq h ht i j] at hn hb
  have hs := abs_le.mp (shift_pair hc hB i j)
  rw [hole,hole]
  apply abs_le.mpr
  constructor <;> linarith only [hs,mul_nonneg (D_pos hc).le hn,
    mul_le_mul_of_nonneg_left hb (D_pos hc).le]

end WeightedHilbert.Bearing.Fill
