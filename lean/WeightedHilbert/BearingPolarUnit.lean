import WeightedHilbert.BearingPolarDefect

/-!
# Unit phases and consecutive pairs

On a block, divide each phase by its model phase and compare
the successive quotients. A block has at most 43 sites.
-/
noncomputable section
open ComplexConjugate
namespace WeightedHilbert.Bearing.Polar
open Profile

variable {n : ℕ} {x b : Fin n → ℝ} {u v : Fin n → ℂ} {a μ : ℝ} {B : Block b}

lemma unit_norm {z : ℂ} (h : z ≠ 0) : ‖unit z‖ = 1 := by
  rw [unit,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

lemma unit_mul (z : ℂ) : (‖z‖ : ℂ) * unit z = z := by
  by_cases h : z = 0
  · simp [h]
  rw [unit,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))]

lemma cis_norm (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

lemma rel_norm {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) : ‖z * conj w‖ = 1 := by
  rw [norm_mul,Complex.norm_conj,hz,hw,one_mul]

lemma rel_dist {w : ℂ} (hw : ‖w‖ = 1) (z γ : ℂ) :
    ‖z - γ * w‖ = ‖z * conj w - γ‖ := by
  have h : w * conj w = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hw,one_pow,Complex.ofReal_one]
  calc
    _ = ‖(z - γ*w) * conj w‖ := by rw [norm_mul,Complex.norm_conj,hw,mul_one]
    _ = _ := by rw [sub_mul,mul_assoc,h,mul_one]

lemma adjacent_dist {z w p q : ℂ} (hw : ‖w‖ = 1) (hp : ‖p‖ = 1) :
    ‖z * conj p - w * conj q‖ = ‖z * conj w - p * conj q‖ := by
  rw [← rel_dist hp,← rel_dist hw]
  congr 1
  ring

lemma sq_add (r s : ℝ) : (r+s)^2 ≤ 2 * (r^2+s^2) := by
  linarith only [sq_nonneg (r-s)]

lemma triangle_sq (z w t : ℂ) :
    ‖z-t‖^2 ≤ 2 * (‖z-w‖^2 + ‖w-t‖^2) := by
  have h : ‖z-t‖ ≤ ‖z-w‖ + ‖w-t‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (z-w) (w-t)
  exact (pow_le_pow_left₀ (norm_nonneg _) h _).trans (sq_add _ _)

lemma transfer {w δ : ℂ} (hw : ‖w‖ = 1) (hd : ‖δ‖ = 1) (z γ p : ℂ) :
    ‖z - (δ*γ)*p‖^2 ≤ 2 * (‖z*conj w - δ‖^2 + ‖w-γ*p‖^2) := by
  refine (triangle_sq z (δ*w) _).trans_eq ?_
  rw [rel_dist hw,mul_assoc,← mul_sub,norm_mul,hd,one_mul]

lemma telescope {k : ℕ} (f : Fin k → ℂ) {T : ℝ} (hT : 0 ≤ T)
    (hs : ∀ i j : Fin k, i.val+1 = j.val → ‖f i - f j‖^2 ≤ T)
    (i t : Fin k) (ht : t.val = 0) : ‖f i - f t‖ ≤ (i.val : ℝ) * √T := by
  induction hj : i.val generalizing i with
  | zero =>
    obtain rfl : i = t := Fin.ext (hj.trans ht.symm)
    simp
  | succ j ih =>
    let l : Fin k := ⟨j,by omega⟩
    have h₁ : ‖f i - f l‖ ≤ √T := by
      rw [norm_sub_rev]
      exact (Real.le_sqrt (norm_nonneg _) hT).mpr (hs l i hj.symm)
    have h₂ := ih l rfl
    have h₃ := norm_add_le (f i - f l) (f l - f t)
    rw [sub_add_sub_cancel] at h₃
    rw [Nat.cast_succ]
    linarith only [h₁,h₂,h₃]

def first (B : Block b) : Fin B.len := ⟨0,by have := B.active; omega⟩

lemma model_sq (B : Block b) (a : ℝ) (i : Fin B.len) :
    ‖Mixture.vector B.len a i‖^2 = B.model a i := Complex.sq_norm _

lemma model_length (B : Block b) (a : ℝ) (i : Fin B.len) :
    √(B.model a i) = ‖Mixture.vector B.len a i‖ := by
  rw [← model_sq,Real.sqrt_sq (norm_nonneg _)]

lemma model_norm (ha : TestPoint a) (i : Fin B.len) :
    ‖modelUnit a i‖ = 1 := by
  have hz : Mixture.vector B.len a i ≠ 0 :=
    Complex.normSq_pos.mp ((B.model_range ha).pos i)
  rw [modelUnit,norm_mul,unit_norm hz,cis_norm,one_mul]

lemma model_scale (B : Block b) (a : ℝ) (i : Fin B.len) :
    target a i = (↑(√(B.model a i)) : ℂ) * modelUnit a i := by
  rw [target,modelUnit,model_length,← mul_assoc,unit_mul]

lemma input_norm (hB : B ∈ retained x b u) (i : Fin B.len) :
    ‖unit (u (B.site i))‖ = 1 := by
  obtain ⟨_,hp,hl⟩ := mem_iff.mp hB
  have hw := hp.trans_le (hl i)
  apply unit_norm
  intro he
  simp only [Block.weights,Profile.sizeOf,mass,he,map_zero,zero_div,mul_zero,lt_self_iff_false] at hw

lemma Partner.unit_norm (p : Partner x b μ u v) (hB : B ∈ retained x b u) (i : Fin B.len) :
    ‖unit (v (B.site i))‖ = 1 := by
  apply Polar.unit_norm
  apply norm_ne_zero_iff.mp
  rw [p.norm hB i]
  have he := input_norm hB i
  intro hz
  rw [norm_eq_zero.mp hz] at he
  simp [unit] at he

def rotation (v : Fin n → ℂ) (a : ℝ) (B : Block b) : ℂ :=
  unit (v (B.site (first B))) * conj (modelUnit a (first B))

lemma aligned (ha : TestPoint a) (p : Partner x b μ u v) (hB : B ∈ retained x b u)
    {T : ℝ} (ht : 0 ≤ T) (h : Adjacent a v B T) (i : Fin B.len) :
    ‖unit (v (B.site i)) - rotation v a B * modelUnit a i‖^2 ≤ 2000 * T := by
  let f := fun j : Fin B.len => unit (v (B.site j)) * conj (modelUnit a j)
  have hs : ∀ i j, i.val+1 = j.val → ‖f i - f j‖^2 ≤ T := by
    intro l r he
    unfold f
    rw [adjacent_dist (p.unit_norm hB r) (model_norm (B := B) ha l)]
    exact h l r he
  rw [rel_dist (model_norm (B := B) ha i)]
  have hi : (i.val : ℝ) ≤ 43 := by exact_mod_cast (show i.val ≤ 43 by have := B.active; omega)
  refine (pow_le_pow_left₀ (norm_nonneg _) (telescope f ht hs i (first B) rfl) 2).trans ?_
  rw [mul_pow,Real.sq_sqrt ht]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (by positivity) hi 2).trans (by norm_num)) ht

end WeightedHilbert.Bearing.Polar
