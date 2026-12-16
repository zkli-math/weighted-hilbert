import WeightedHilbert.BearingRow

/-!
# The original gaps of a selected block

All comparisons use the original radii, including those of sites with zero
coefficient. We bound the largest spacing in terms of the smallest by
accumulating the additive errors from at most 42 gaps.
-/
noncomputable section
namespace WeightedHilbert.Bearing.Inter
open Profile Finset

variable {n k : ℕ} {b x : Fin n → ℝ} {B : Block b} {c : ℝ}

def start (B : Block b) : Fin B.len := ⟨0,by have := B.active; omega⟩
def finish (B : Block b) : Fin B.len := ⟨B.len-1,by have := B.active; omega⟩

@[simp] lemma site_start (B : Block b) : B.site (start B) = B.first :=
  Fin.ext (by rw [Block.val]; simp [start])

@[simp] lemma site_finish (B : Block b) : B.site (finish B) = B.last :=
  Fin.ext (by rw [Block.val]; have := B.count; have := B.active; dsimp [finish]; omega)

lemma radius_min (B : Block b) : ∃ i, radius B = b (B.site i) := by
  unfold radius
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' (s := univ) ⟨start B,mem_univ _⟩
    (fun i => b (B.site i))
  exact ⟨i,hi⟩

lemma radius_pos (hb : ∀ i, 0 < b i) (B : Block b) : 0 < radius B := by
  obtain ⟨i,hi⟩ := radius_min B
  rw [hi]
  exact hb _

lemma radius_le (B : Block b) (i : Fin B.len) : radius B ≤ b (B.site i) :=
  inf'_le (fun j => b (B.site j)) (mem_univ i)

lemma radius_first (B : Block b) : radius B ≤ b B.first := by
  simpa only [site_start] using radius_le B (start B)

lemma radius_last (B : Block b) : radius B ≤ b B.last := by
  simpa only [site_finish] using radius_le B (finish B)

lemma err_nn (hx : StrictMono x) (hb : Admissible x b) (B : Block b) : 0 ≤ errB x B :=
  sum_nonneg fun i _ => (B.distortion_bounds hx hb i).1

private lemma osc (hk : k ≤ 43) (f : Fin k → ℝ) (hc : 0 ≤ c)
    (he : ∀ i j, i.val+1 = j.val → |f j-f i| ≤ c) (i j : Fin k) :
    |f j-f i| ≤ 84*c := by
  cases k with
  | zero => exact i.elim0
  | succ k =>
    have aux (r : Fin (k+1)) : |f r - f 0| ≤ (r.val:ℝ)*c := by
      induction r using Fin.induction with
      | zero => simp
      | succ r ih =>
        refine (abs_sub_le _ (f r.castSucc) _).trans ?_
        refine (add_le_add (he _ _ rfl) ih).trans_eq ?_
        rw [Fin.val_succ,Fin.coe_castSucc,Nat.cast_add,Nat.cast_one]
        ring
    have hi : (i.val : ℝ) ≤ 42 := by exact_mod_cast (show i.val ≤ 42 by omega)
    have hj : (j.val : ℝ) ≤ 42 := by exact_mod_cast (show j.val ≤ 42 by omega)
    refine (abs_sub_le _ (f 0) _).trans ?_
    rw [abs_sub_comm (f 0)]
    linarith only [aux i,aux j,mul_le_mul_of_nonneg_right hi hc,mul_le_mul_of_nonneg_right hj hc]

lemma gap_error (hx : StrictMono x) (hb : Admissible x b) (B : Block b)
    {i j : Fin B.len} (hij : i.val+1 = j.val) :
    let g := x (B.site j)-x (B.site i)
    max (b (B.site i)) (b (B.site j)) ≤ g ∧
      g - min (b (B.site i)) (b (B.site j)) ≤ errB x B * g := by
  have he := B.step hij
  have hlt : B.site i < B.site j := by omega
  refine ⟨Compression.max_le_gap hx hb hlt,?_⟩
  have h := single_le_sum (f := B.distortion x) (fun t _ => (B.distortion_bounds hx hb t).1)
    (mem_univ i)
  have h₁ : i.val+1 < B.len := by omega
  have h₂ : (⟨i.val+1,h₁⟩ : Fin B.len) = j := Fin.ext hij
  rw [Block.distortion,dif_pos h₁] at h
  dsimp only at h
  rw [h₂] at h
  have hg := sub_pos.mpr (hx hlt)
  have h₃ := mul_le_mul_of_nonneg_right h hg.le
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hg.ne'] at h₃
  exact h₃

lemma gap_comparison (hx : StrictMono x) (hb : Admissible x b)
    (hsmall : errB x B ≤ 1/10^6) {i j : Fin B.len} (hij : i.val+1 = j.val) :
    let g := x (B.site j)-x (B.site i)
    g ≤ 2*b (B.site i) ∧ |b (B.site j)-b (B.site i)| ≤ errB x B * g := by
  obtain ⟨hl,ht⟩ := gap_error hx hb B hij
  obtain ⟨hi,hj⟩ := max_le_iff.mp hl
  have hpos := (hb.pos _).trans_le hi
  have hs := mul_le_mul_of_nonneg_right hsmall hpos.le
  have h₁ := min_le_left (b (B.site i)) (b (B.site j))
  have h₂ := min_le_right (b (B.site i)) (b (B.site j))
  dsimp only
  refine ⟨by linarith only [ht,hs,h₁,hpos],abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [ht,h₁,h₂,hi,hj]

lemma spacing_range (hx : StrictMono x) (hb : Admissible x b)
    (hsmall : errB x B ≤ 1/10^6) (i : Fin B.len) :
    radius B ≤ b (B.site i) ∧ b (B.site i) ≤ radius B * (1 + 1000*errB x B) := by
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun j => b (B.site j)) ⟨i,mem_univ _⟩
  obtain ⟨j,hj⟩ := radius_min B
  have hp := hb.pos (B.site k)
  have hn := err_nn hx hb B
  have h₁ : ∀ r s : Fin B.len, r.val + 1 = s.val →
      |b (B.site s)-b (B.site r)| ≤ errB x B * (2*b (B.site k)) := by
    intro r s hrs
    obtain ⟨hl,ht⟩ := gap_comparison hx hb hsmall hrs
    exact ht.trans (mul_le_mul_of_nonneg_left
      (hl.trans (mul_le_mul_of_nonneg_left (hk r (mem_univ _)) (by norm_num))) hn)
  have hbnd := osc (by have := B.active; omega : B.len ≤ 43) (fun r => b (B.site r))
    (by positivity : 0 ≤ errB x B * (2*b (B.site k))) h₁ j k
  have ht := (le_abs_self _).trans hbnd
  rw [← hj] at ht
  have h₂ : b (B.site k) ≤ 2 * radius B := by
    linarith only [ht,mul_le_mul_of_nonneg_right hsmall hp.le,hp]
  refine ⟨radius_le B i,(hk i (mem_univ _)).trans ?_⟩
  linarith only [ht,mul_le_mul_of_nonneg_left h₂ hn,mul_nonneg hn (radius_pos hb.pos B).le]

lemma steps (hx : StrictMono x) (hb : Admissible x b) (hsmall : errB x B ≤ 1/10^6)
    {i j : Fin B.len} (hij : i.val+1 = j.val) :
    let g := x (B.site j)-x (B.site i)
    radius B ≤ g ∧ g ≤ 2*radius B ∧ g - radius B ≤ 1010*errB x B*radius B := by
  obtain ⟨hl,ht⟩ := gap_error hx hb B hij
  have hp := radius_pos hb.pos B
  have hn := err_nn hx hb B
  have hi := spacing_range hx hb hsmall i
  have h₁ := (gap_comparison hx hb hsmall hij).1
  have h₂ := min_le_left (b (B.site i)) (b (B.site j))
  have emp := mul_le_mul_of_nonneg_right hsmall hp.le
  have h₃ : x (B.site j)-x (B.site i) ≤ 4*radius B := by linarith only [emp,h₁,hi.2,hp]
  have h₄ : x (B.site j)-x (B.site i) - radius B ≤ 1010*errB x B*radius B := by
    linarith only [ht,h₂,hi.2,mul_le_mul_of_nonneg_left h₃ hn,mul_nonneg hn hp.le]
  exact ⟨hi.1.trans ((le_max_left _ _).trans hl),by linarith only [h₄,hp,emp],h₄⟩

theorem grid_error (hx : StrictMono x) (hb : Admissible x b)
    (hsmall : errB x B ≤ 1/10^6) (i : Fin B.len) :
    |x (B.site i) - (x B.first-radius B + radius B * grid B.len i)| ≤
      100000*errB x B*radius B := by
  let f (j : Fin B.len) := x (B.site j) - (x B.first-radius B + radius B * grid B.len j)
  have hf : f (start B) = 0 := by
    dsimp only [f]
    rw [site_start,grid,show (start B).val = 0 by rfl,Nat.cast_zero]
    ring
  have hp := radius_pos hb.pos B
  have hn := err_nn hx hb B
  have hs (j k : Fin B.len) (h : j.val + 1 = k.val) :
      |f k - f j| ≤ 1010*errB x B*radius B := by
    have he : f k - f j = x (B.site k) - x (B.site j) - radius B := by
      dsimp only [f,grid]
      rw [← h,Nat.cast_add,Nat.cast_one]
      ring
    obtain ⟨hl,_,hu⟩ := steps hx hb hsmall h
    rw [he,abs_of_nonneg (sub_nonneg.mpr hl)]
    exact hu
  have ht := osc (by have := B.active; omega : B.len ≤ 43) f
    (by positivity : 0 ≤ 1010*errB x B*radius B) hs (start B) i
  rw [hf,sub_zero] at ht
  exact ht.trans (by linarith only [mul_nonneg hn hp.le])

theorem sound (hx : StrictMono x) (hb : Admissible x b) (hsmall : errB x B ≤ 1/10^6) :
    Sound (row x B) := by
  refine ⟨B.active,radius_pos hb.pos B,err_nn hx hb B,hsmall,?_,?_,?_,?_,
    grid_error hx hb hsmall,?_⟩
  · intro i
    dsimp only [row]
    rw [sub_add_cancel]
    exact hx.monotone (B.bounds i).1
  · intro i
    dsimp only [row]
    rw [add_sub_cancel_right]
    exact hx.monotone (B.bounds i).2
  · intro i j hij
    have h : B.site i < B.site j := by rw [Fin.lt_def,Block.val,Block.val]; omega
    exact (radius_le B i).trans ((le_max_left _ _).trans (Compression.max_le_gap hx hb h))
  · intro i j hij
    exact (steps hx hb hsmall hij).2.1
  · have he := grid_error hx hb hsmall (finish B)
    have hn : 1 ≤ B.len := by have := B.active; omega
    have hv : grid B.len (finish B) = B.len := by
      dsimp [grid,finish]
      rw [Nat.cast_sub hn,Nat.cast_one]
      ring
    rw [site_finish,hv] at he
    dsimp only [row]
    exact (le_of_eq (congrArg abs (by ring))).trans he

end WeightedHilbert.Bearing.Inter
