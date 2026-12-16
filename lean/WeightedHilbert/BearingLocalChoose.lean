import WeightedHilbert.BearingLocal

/-!
# Scales for separate marked blocks

For each marked observer take the minimum of R and a ratio for each
target in a different marked block. Multiplying the two directional
constraints gives the separation, while the inverse fourth power in
one direction is exactly the corresponding entrance kernel.
-/
noncomputable section
namespace WeightedHilbert.Bearing.Band.Local
open Profile Strings Finset
open scoped Classical

variable {m n : ℕ} {f : Tab.Data.Files} {a μ R : ℝ} {x b y : Fin n → ℝ}
  {i j : Fin n}

namespace Choice

def root (p q : ℝ) := √(√(p*q^3))

lemma root_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < root p q := by
  unfold root
  positivity

lemma root_pow {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : root p q ^ 4 = p*q^3 := by
  rw [root,show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]

lemma root_mul {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : root p q * root q p = p*q := by
  rw [root,root,← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity),
    show p*q^3 * (q*p^3) = ((p*q)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq (by positivity)]

def allowance (x b : Fin n → ℝ) (i j : Fin n) := |x i-x j| / root (b i) (b j)

lemma one_le_allowance (hb : Admissible x b) (hi : ActiveBlock b i) (h : ¬ Out.Same b i j) :
    1 ≤ allowance x b i j := by
  have hne : i ≠ j := by
    rintro rfl
    obtain ⟨⟨B,I⟩,_,he⟩ := mem_image.mp (Polar.covered hi)
    exact h ⟨B,I,I,he,he⟩
  have hp := hb.sep i j hne
  have hq := (hb.sep j i hne.symm).trans_eq (abs_sub_comm _ _)
  rw [allowance,one_le_div (root_pos (hb.pos i) (hb.pos j))]
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (abs_nonneg _)
  rw [root_pow (hb.pos _) (hb.pos _)]
  exact (mul_le_mul hp (pow_le_pow_left₀ (hb.pos j).le hq 3)
    (pow_nonneg (hb.pos j).le _) (abs_nonneg _)).trans_eq (by ring)

lemma product (hb : ∀ i, 0 < b i) (x : Fin n → ℝ) (i j : Fin n) :
    allowance x b i j * allowance x b j i * (b i*b j) = |x i-x j|^2 := by
  rw [allowance,allowance,abs_sub_comm (x j),div_mul_div_comm,
    root_mul (hb i) (hb j),div_mul_cancel₀ _ (mul_pos (hb i) (hb j)).ne',sq]

def candidates (x b : Fin n → ℝ) (R : ℝ) (i : Fin n) :=
  insert R ((univ.filter fun j => ActiveBlock b j ∧ ¬ Out.Same b i j).image (allowance x b i))

def scale (x b : Fin n → ℝ) (R : ℝ) (i : Fin n) :=
  if ActiveBlock b i then (candidates x b R i).min' (insert_nonempty R _) else 1

lemma attained (x : Fin n → ℝ) (R : ℝ) (hi : ActiveBlock b i) :
    scale x b R i = R ∨ ∃ j, ActiveBlock b j ∧ ¬ Out.Same b i j ∧
      scale x b R i = allowance x b i j := by
  have h : scale x b R i ∈ candidates x b R i := by rw [scale,if_pos hi]; exact min'_mem _ _
  rcases mem_insert.mp h with h|h
  · exact Or.inl h
  obtain ⟨j,hj,he⟩ := mem_image.mp h
  exact Or.inr ⟨j,(mem_filter.mp hj).2.1,(mem_filter.mp hj).2.2,he.symm⟩

lemma scale_le (x : Fin n → ℝ) (R : ℝ) (hi : ActiveBlock b i)
    (hj : ActiveBlock b j) (h : ¬ Out.Same b i j) :
    scale x b R i ≤ allowance x b i j := by
  rw [scale,if_pos hi]
  exact min'_le _ _ (mem_insert_of_mem (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj,h⟩,rfl⟩))

theorem scales (hb : Admissible x b) (hR : 1 ≤ R) : Scales x b (scale x b R) R := by
  have lower (i : Fin n) : 1 ≤ scale x b R i := by
    by_cases hi : ActiveBlock b i
    · rcases attained x R hi with e | ⟨j,_,h,e⟩
      · rwa [e]
      · rw [e]; exact one_le_allowance hb hi h
    · rw [scale,if_neg hi]
  constructor
  · intro i
    refine ⟨lower _,?_⟩
    unfold scale
    split
    · exact min'_le _ _ (mem_insert_self _ _)
    · exact hR
  · intro i hi
    rw [scale,if_neg hi]
  intro i j hi hj h
  have h' : ¬ Out.Same b j i := fun e => h e.symm
  have h₁ := mul_le_mul (scale_le x R hi hj h) (scale_le x R hj hi h')
    (zero_le_one.trans (lower j)) (zero_le_one.trans (one_le_allowance hb hi h))
  exact (mul_le_mul_of_nonneg_right h₁ (mul_pos (hb.pos _) (hb.pos _)).le).trans_eq
    (product hb.pos x i j)

open RateTravel

lemma price_allowance (hx : StrictMono x) (hb : Admissible x b) (hy : StrictMono y)
    (hc : ClosedGaps n y b) (u : Fin n → ℂ) (hj : ActiveBlock b j) (h : ¬ Out.Same b i j) :
    Profile.sizeOf b u i * (1 / allowance x b i j ^ 4) ≤ Out.marked y b u i j := by
  obtain ⟨⟨B,I⟩,_,hj'⟩ := mem_image.mp (Polar.covered hj)
  change B.site I = j at hj'
  subst j
  have hi := Out.observer_outside B I h
  have hd : 0 < blockDist y i B := by
    rw [blockDist_eq hy B hi,abs_pos,sub_ne_zero]
    apply hy.injective.ne
    obtain ⟨hl,hr⟩ := entry_bounds i B
    omega
  have hd' : blockDist y i B ≤ |x i - x (B.site I)| := by
    rw [abs_sub_comm (x i)]
    exact (inf'_le (fun j => |y j-y i|) (mem_Icc.mpr (B.bounds I))).trans
      (Inter.contracted hx hb hy hc _ _)
  have h₁ := hb.pos i
  have h₂ := hb.pos (B.site I)
  have h₃ := hb.pos B.first
  have hw := size_nonneg hb.pos u i
  have hp := stretch_pos
  refine le_trans ?_ (Out.marked_le hb.pos y u i B I)
  rw [blockTerm,if_pos hi,allowance,div_pow,one_div_div,root_pow h₁ h₂,
    ← mul_div_assoc,← mul_div_assoc]
  refine div_le_div₀ (by positivity) ?_ (pow_pos hd _) (pow_le_pow_left₀ hd.le hd' _)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂.le (Out.target_radius hb.pos B I) 3)
    (mul_nonneg hw h₁.le)).trans_eq (by ring)

lemma price_site (hx : StrictMono x) (hb : Admissible x b) (hy : StrictMono y)
    (hc : ClosedGaps n y b) (u : Fin n → ℂ) (R : ℝ) (i : Fin n) :
    Profile.sizeOf b u i * (1 / scale x b R i ^ 4) ≤
      Profile.sizeOf b u i / R^4 +
        (if ActiveBlock b i then 0 else Profile.sizeOf b u i) +
          ∑ j, Out.marked y b u i j := by
  have hw := size_nonneg hb.pos u i
  have hR : 0 ≤ Profile.sizeOf b u i / R^4 := div_nonneg hw (by positivity)
  have hm : 0 ≤ ∑ j, Out.marked y b u i j := sum_nonneg fun j _ => Out.marked_nn hb.pos y u i j
  by_cases hi : ActiveBlock b i
  · rw [if_pos hi,add_zero]
    rcases attained x R hi with e|⟨j,hj,h,e⟩
    · rw [e,← mul_div_assoc,mul_one]
      exact le_add_of_nonneg_right hm
    · rw [e]
      refine (price_allowance hx hb hy hc u hj h).trans ?_
      exact (single_le_sum (fun j _ => Out.marked_nn hb.pos y u i j) (mem_univ j)).trans
        (le_add_of_nonneg_left hR)
  · rw [scale,if_neg hi,if_neg hi,one_pow,div_one,mul_one]
    exact (le_add_of_nonneg_left hR).trans (le_add_of_nonneg_right hm)

theorem price_sum (hx : StrictMono x) (hb : Admissible x b) (hy : StrictMono y)
    (hc : ClosedGaps n y b) (u : Fin n → ℂ) (R : ℝ) :
    pay b (fun i => 1 / scale x b R i ^ 4) u ≤ W b u / R^4 + outside b u +
      (43 * stretch^3) * blockTravel y b u := by
  refine (sum_le_sum fun i _ => price_site hx hb hy hc u R i).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_div]
  exact add_le_add le_rfl (Out.marked_sum hb.pos y u)

def constant (a : ℝ) := 1 + 10^8 + 43 * stretch^3 * blockConstant a

theorem constant_pos (hc : Crossing a μ) : 0 < constant a := by
  have hs := stretch_pos
  have hb := blockConstant_pos hc.test
  unfold constant
  positivity

theorem bound (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (h : Polar.Setup x b a μ) (u : Fin n → ℂ) (R : ℝ) :
    pay b (fun i => 1 / scale x b R i ^ 4) u ≤
      constant a * (defect x b u μ + W b u / R^4) := by
  obtain ⟨y,hy,hyb,hcl,hmove⟩ :=
    Compression.exists_closed phaseIdentity phaseMaximum h.mono h.nearest (mass_nonneg u)
  have hs := stretch_pos
  have ha := blockConstant_pos h.crossing.test
  have h₁ := blockTravel_bound hr ht h.crossing.test
    (le_trans (by decide : 1 ≤ 2) h.count) hy hyb hcl u
  rw [h.crossing.at_min] at h₁
  have hgap : μ * W b u - energy y (mass u) 0 ≤ defect x b u μ :=
    sub_le_sub_left ((le_abs_self _).trans
      ((abs_H_le_energy phaseIdentity phaseMaximum h.mono.injective u).trans hmove)) _
  have h₂ := mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_left hgap ha.le))
    (show 0 ≤ 43 * stretch^3 by positivity)
  have hw : 0 ≤ W b u / R^4 := div_nonneg (W_nonneg h.nearest.toAdmissible u) (by positivity)
  have hv : 0 ≤ 43 * stretch^3 * blockConstant a := by positivity
  refine (price_sum h.mono h.nearest.toAdmissible hy hcl u R).trans ?_
  unfold constant
  linarith only [h₂,h.outside_le u,h.defect_nn u,hw,mul_nonneg hv hw]

end Choice

/-- One choice of scales works for all vectors on the list. The scales
are determined only by the original positions, the spacings and R. -/
theorem choose_of_checks (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (hc : Crossing a μ) : Choose μ := by
  refine ⟨Choice.constant a,Choice.constant_pos hc,?_⟩
  intro n x b hn hx hb u R hR
  exact ⟨Choice.scale x b R,Choice.scales hb.toAdmissible hR,
    Choice.bound hr ht (Polar.setup hr ht hc hn hx hb) u R⟩

end WeightedHilbert.Bearing.Band.Local
