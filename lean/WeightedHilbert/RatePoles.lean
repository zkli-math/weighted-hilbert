import WeightedHilbert.RateWindow

/-!
# Comparison of pole densities

On the test interval of site i the density of another site j can be
estimated with either its distance or its weight. We use the first
bound at distant indices and the second for the nearby exceptions.
-/
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace WeightedHilbert.Rate
open Strings Stopping Regular Gap
variable {n m : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {a μ : ℝ} {f : Tab.Data.Files}

def kernel (x b : Fin n → ℝ) (i j : Fin n) :=
  b i * b j / |x i - x j|^2

lemma kernel_nn (hb : Admissible x b) (i j : Fin n) : 0 ≤ kernel x b i j :=
  div_nonneg (mul_nonneg (hb.pos i).le (hb.pos j).le) (sq_nonneg _)

lemma kernel_le (hb : Admissible x b) {i j : Fin n} (hi : i ≠ j) :
    kernel x b i j ≤ 1 := by
  have h := hb.sep j i (Ne.symm hi)
  rw [abs_sub_comm] at h
  have ht := hb.sep i j hi
  have hd := (hb.pos i).trans_le ht
  rw [kernel,div_le_iff₀ (by positivity),one_mul,pow_two]
  exact mul_le_mul ht h (hb.pos j).le hd.le

def Localized (x b : Fin n → ℝ) (i : Fin n) (z : ℝ) :=
    3/10 * b i ≤ z - x i ∧ z - x i ≤ 31/100 * b i

variable {i j : Fin n} {z : ℝ}

lemma far_site (hb : Admissible x b) (hl : Localized x b i z) (hne : i ≠ j) :
    |x i-x j| ≤ 2*|z-x j| := by
  have ht := abs_sub_le (x i) z (x j)
  have hi := hb.pos i
  rw [abs_sub_comm (x i) z,abs_of_nonneg (by linarith only [hl.1,hi] : 0 ≤ z-x i)] at ht
  linarith only [ht,hl.2,hb.sep i j hne,hi]

lemma far_all (hb : Admissible x b) (hl : Localized x b i z) (j : Fin n) :
    3/10 * b j ≤ |z-x j| := by
  by_cases hi : i = j
  · subst j; exact hl.1.trans (le_abs_self _)
  · have h := hb.sep j i (Ne.symm hi)
    rw [abs_sub_comm] at h
    linarith only [h,hb.pos j,far_site hb hl hi]

lemma main_pole (hb : Admissible x b) (hl : Localized x b i z) (u : Fin n → ℂ) :
    Profile.sizeOf b u i ≤ b i * pole x (mass u) i z ∧
    b i * pole x (mass u) i z ≤ 12 * Profile.sizeOf b u i := by
  have h := hb.pos i
  have hz : 0 < z-x i := by linarith only [h,hl.1]
  have hm := mass_nonneg u i
  have h₁ : (z-x i)^2 ≤ (b i)^2 := pow_le_pow_left₀ hz.le (by linarith only [hl.2,h]) _
  have h₂ : (b i)^2 ≤ 12 * (z-x i)^2 := by
    have ht := pow_le_pow_left₀ (by positivity) hl.1 2
    linarith only [ht,sq_nonneg (b i)]
  unfold Profile.sizeOf pole
  constructor
  · field_simp
    linarith only [mul_le_mul_of_nonneg_right h₁ hm]
  · field_simp
    linarith only [mul_le_mul_of_nonneg_right h₂ hm]

lemma other_pole (hb : Admissible x b) (hl : Localized x b i z) (hi : i ≠ j) (u : Fin n → ℂ) :
    b i * pole x (mass u) j z ≤ 4*(Profile.sizeOf b u j * kernel x b i j) := by
  have h := hb.pos i
  have h' := hb.pos j
  have hd := h.trans_le (hb.sep i j hi)
  have hq := far_site hb hl hi
  have hz : 0 < |z-x j| := by linarith only [hd,hq]
  have hd' : |x i-x j|^2 ≤ 4*|z-x j|^2 := by
    have := pow_le_pow_left₀ hd.le hq 2
    linarith only [this]
  unfold Profile.sizeOf kernel pole
  rw [← sq_abs (z-x j)]
  have hm := mass_nonneg u j
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hd' hm,mul_le_mul_of_nonneg_right hd' (mul_nonneg h.le hm)]

variable (p : Plan x b u a)
lemma omitted_covers (j : Fin n) (h : ¬interior p j) :
    Profile.sizeOf b u j ≤ omitted p j := by
  unfold omitted
  by_cases hi : ActiveBlock b j
  · have hm : Modest (p.r j) (p.l j) := by by_contra hh; exact h ⟨hi,hh⟩
    rw [if_pos hi,zero_add,Plan.cheap,if_pos hm]
    exact le_rfl
  rw [if_neg hi]
  exact le_add_of_nonneg_right (p.cheap_nonneg j)

def smallTerm (i j : Fin n) := if apart i j then 0 else omitted p j

def received (x b : Fin n → ℝ) (u : Fin n → ℂ) (i j : Fin n) :=
  if apart i j then Profile.sizeOf b u j * kernel x b i j else 0

lemma smallTerm_nn (i j : Fin n) : 0 ≤ smallTerm p i j := by
  unfold smallTerm; split <;> [exact le_rfl; exact omitted_nn p j]

lemma received_nn (hb : Admissible x b) (u : Fin n → ℂ) (i j : Fin n) :
    0 ≤ received x b u i j := by
  unfold received
  split <;> [exact mul_nonneg (Profile.size_nonneg hb.pos _ _) (kernel_nn hb _ _); exact le_rfl]

lemma outsider (hb : Admissible x b) (hl : Localized x b i z) (hj : j ∈ (window p i)ᶜ) :
    b i * pole x (mass u) j z ≤
      12 * (smallTerm p i j + received x b u i j) := by
  have hw := Profile.size_nonneg hb.pos u j
  unfold smallTerm received
  split_ifs with h
  · linarith only [other_pole hb hl (apart_ne h) u,mul_nonneg hw (kernel_nn hb i j)]
  have hn : ¬interior p j := fun h' => mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,h',h⟩)
  have hm := omitted_covers p j hn
  by_cases he : i = j
  · subst j
    linarith only [(main_pole hb hl u).2,hm]
  have ht := mul_le_mul_of_nonneg_left (kernel_le hb he) hw
  linarith only [other_pole hb hl he u,hw,ht,hm]

end WeightedHilbert.Rate
