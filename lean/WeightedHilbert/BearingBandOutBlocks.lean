import WeightedHilbert.BearingBand

/-!
# Pairs belonging to distinct blocks

The ordered pairs in the grouped sum form a subset of the ordered pairs
in the original list. A marked target outside the observer's block is
charged to the fourth-power estimate for the whole target block.
-/
noncomputable section
namespace WeightedHilbert.Bearing.Band.Out
open Finset Profile Strings RateTravel
open scoped Classical

variable {n : ℕ} {x y b : Fin n → ℝ} {i j : Fin n}

def Same (b : Fin n → ℝ) (i j : Fin n) :=
  ∃ (B : Block b) (p q : Fin B.len), B.site p = i ∧ B.site q = j

lemma Same.symm (h : Same b i j) : Same b j i := by
  obtain ⟨B,p,q,hp,hq⟩ := h
  exact ⟨B,q,p,hq,hp⟩

def embedPair : (Σ B : Block b, Fin B.len × Fin B.len) → Fin n × Fin n :=
  fun w => (w.1.site w.2.1,w.1.site w.2.2)

lemma embedPair_injective (hb : ∀ i, 0 < b i) : Function.Injective (embedPair (b := b)) := by
  rintro ⟨A,p,q⟩ ⟨B,r,s⟩ h
  change (A.site p,A.site q) = (B.site r,B.site s) at h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  have eq := A.unique hb B p (by rw [h₁]; exact (B.bounds r).1) (by rw [h₁]; exact (B.bounds r).2)
  subst B
  have hp : p = r := Fin.ext (by have := A.val p; have := A.val r; omega)
  have hq : q = s := Fin.ext (by have := A.val q; have := A.val s; omega)
  rw [hp,hq]

lemma grouped_eq (hb : ∀ i, 0 < b i) (x : Fin n → ℝ) (u : Fin n → ℂ) (K : ℕ) :
    grouped x b u K = ∑ i, ∑ j, if Same b i j then term x u K i j else 0 := by
  let f (w : Σ B : Block b, Fin B.len × Fin B.len) :=
    term x u K (embedPair w).1 (embedPair w).2
  let g (r : Fin n × Fin n) :=
    if Same b r.1 r.2 then term x u K r.1 r.2 else 0
  have h : ∑ w, f w = ∑ r, g r := by
    refine Fintype.sum_of_injective embedPair (embedPair_injective hb) f g ?_ ?_
    · rintro ⟨i,j⟩ hn
      have hs : ¬ Same b i j := by
        rintro ⟨B,p,q,rfl,rfl⟩
        exact hn ⟨⟨B,p,q⟩,rfl⟩
      exact if_neg hs
    · rintro ⟨B,p,q⟩
      exact (if_pos (show Same b (B.site p) (B.site q) from ⟨B,p,q,rfl,rfl⟩)).symm
  rw [Fintype.sum_sigma f,Fintype.sum_prod_type g] at h
  refine Eq.trans ?_ h
  exact sum_congr rfl fun B _ => (Fintype.sum_prod_type (fun r => f ⟨B,r⟩)).symm

def remainder (x b : Fin n → ℝ) (u : Fin n → ℂ) (K : ℕ) (i j : Fin n) :=
  if Same b i j then 0 else term x u K i j

lemma diff_eq (hb : ∀ i, 0 < b i) (x : Fin n → ℝ) (u : Fin n → ℂ) (K : ℕ) :
    partialSum x u K - grouped x b u K = ∑ i, ∑ j, remainder x b u K i j := by
  rw [partialSum,grouped_eq hb,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : Same b i j <;> simp [remainder,h]

def marked (y b : Fin n → ℝ) (u : Fin n → ℂ) (i j : Fin n) :=
  ∑ B : Block b, ∑ I : Fin B.len,
    if B.site I = j then stretch^3 * blockTerm y b u i B else 0

lemma piece_nn (hb : ∀ i, 0 < b i) (y : Fin n → ℝ) (u : Fin n → ℂ)
    (i j : Fin n) (B : Block b) (I : Fin B.len) :
    0 ≤ if B.site I = j then stretch^3 * blockTerm y b u i B else 0 := by
  split
  · exact mul_nonneg (pow_nonneg stretch_pos.le _) (Inter.blockTerm_nn hb y u B i)
  · exact le_rfl

lemma marked_nn (hb : ∀ i, 0 < b i) (y : Fin n → ℝ) (u : Fin n → ℂ) (i j : Fin n) :
    0 ≤ marked y b u i j := sum_nonneg fun B _ => sum_nonneg fun I _ => piece_nn hb y u i j B I

lemma marked_le (hb : ∀ i, 0 < b i) (y : Fin n → ℝ) (u : Fin n → ℂ)
    (i : Fin n) (B : Block b) (I : Fin B.len) :
    stretch^3 * blockTerm y b u i B ≤ marked y b u i (B.site I) := by
  have hk := single_le_sum (fun J _ => piece_nn hb y u i (B.site I) B J) (mem_univ I)
  rw [if_pos rfl] at hk
  exact hk.trans (single_le_sum
    (fun A _ => sum_nonneg (s := univ) fun J _ => piece_nn hb y u i (B.site I) A J) (mem_univ B))

theorem marked_sum (hb : ∀ i, 0 < b i) (y : Fin n → ℝ) (u : Fin n → ℂ) :
    (∑ i, ∑ j, marked y b u i j) ≤ (43 * stretch^3) * blockTravel y b u := by
  rw [blockTravel,sum_comm (f := fun B i => blockTerm y b u i B),mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold marked
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun B _ => ?_
  rw [sum_comm]
  simp only [Fintype.sum_ite_eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (B.len:ℝ) ≤ 43 := by exact_mod_cast (show B.len ≤ 43 by have := B.active; omega)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hn
    (mul_nonneg (pow_nonneg stretch_pos.le _) (Inter.blockTerm_nn hb y u B i))

lemma observer_outside (B : Block b) (I : Fin B.len) (h : ¬ Same b i (B.site I)) :
    i < B.first ∨ B.last < i := by
  by_contra! hi
  have hc := B.count
  let J : Fin B.len := ⟨i.val - B.first.val,by omega⟩
  exact h ⟨B,J,I,Fin.ext (by rw [B.val]; dsimp [J]; omega),rfl⟩

lemma target_radius (hb : ∀ i, 0 < b i) (B : Block b) (I : Fin B.len) :
    b (B.site I) ≤ stretch * b B.first := by
  have ht := (ratios_inside B.inside le_rfl (B.bounds I).2 (B.bounds I).1).1
  have hc := B.active
  have hv := B.val I
  exact ht.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16/15)
      (show (B.site I).val-B.first.val ≤ 42 by omega)) (hb _).le)

/-- With the smaller spacing at the observer, the square of the kernel
is bounded by the fourth-power block cost after shortening. -/
theorem marked_pair (hx : StrictMono x) (hb : Admissible x b)
    (hy : StrictMono y) (hc : ClosedGaps n y b) (u : Fin n → ℂ)
    (hj : ActiveBlock b j) (hout : ¬ Same b i j) (hsmall : b i ≤ b j) :
    Profile.sizeOf b u i * (Rate.kernel x b i j)^2 ≤ marked y b u i j := by
  obtain ⟨⟨B,I⟩,_,hj'⟩ := mem_image.mp (Polar.covered hj)
  change B.site I = j at hj'
  subst j
  have hi := observer_outside B I hout
  have hd : 0 < blockDist y i B := by
    rw [blockDist_eq hy B hi,abs_pos,sub_ne_zero]
    apply hy.injective.ne
    obtain ⟨hl,hr⟩ := entry_bounds i B
    omega
  have hd' : blockDist y i B ≤ |x i - x (B.site I)| := by
    rw [abs_sub_comm (x i)]
    exact (inf'_le (fun j => |y j-y i|) (mem_Icc.mpr (B.bounds I))).trans
      (Inter.contracted hx hb hy hc _ _)
  have hk := target_radius hb.pos B I
  have h₁ := hb.pos i
  have h₂ := hb.pos (B.site I)
  have h₃ := hb.pos B.first
  have hw := size_nonneg hb.pos u i
  have hp := stretch_pos
  refine le_trans ?_ (marked_le hb.pos y u i B I)
  rw [blockTerm,if_pos hi,Rate.kernel,div_pow,← pow_mul,
    show 2*2 = (4:ℕ) from rfl,← mul_div_assoc,← mul_div_assoc]
  refine div_le_div₀ (by positivity) ?_ (pow_pos hd _) (pow_le_pow_left₀ hd.le hd' _)
  calc
    _ = (Profile.sizeOf b u i * b i) * (b i * b (B.site I)^2) := by ring
    _ ≤ (Profile.sizeOf b u i * b i) * (b (B.site I) * b (B.site I)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)) (by positivity)
    _ = (Profile.sizeOf b u i * b i) * b (B.site I)^3 := by ring
    _ ≤ (Profile.sizeOf b u i * b i) * (stretch * b B.first)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂.le hk _) (by positivity)
    _ = _ := by ring

end WeightedHilbert.Bearing.Band.Out
