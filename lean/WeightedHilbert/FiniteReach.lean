import WeightedHilbert.FiniteSplit

/-!
# A compact region for a fixed number of points

Put one site of maximal radius at zero, scale the maximal radius to
one, and normalize the weight. A sufficiently large cross term then
propagates bounds for the radii and coordinates.
-/
noncomputable section
open Finset ComplexConjugate
open scoped Classical
namespace WeightedHilbert.FixedSize
open Rate
variable {n m : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {δ : ℝ}

structure Normal (x b : Fin n → ℝ) (u : Fin n → ℂ) : Prop where
  adm : Admissible x b
  cap : ∀ i, b i ≤ 1
  origin : ∃ i, b i = 1 ∧ x i = 0
  wt : W b u = 1

lemma homogeneous {B q : ℝ} (hB : 0 < B) (hq : 0 < q) (a : ℝ)
    (x : Fin n → ℝ) (u : Fin n → ℂ) :
    hilbertSum (fun i => (x i-a)/B) (fun i => u i / (q:ℂ)) =
      ((B / q^2 : ℝ) : ℂ) * hilbertSum x u := by
  simp only [hilbertSum,Finset.mul_sum,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_sub,map_div₀,Complex.conj_ofReal]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  have h : (B:ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have h' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [← sub_div,sub_sub_sub_cancel_right,div_div_eq_mul_div]
  by_cases he : (x i:ℂ) - (x j:ℂ) = 0
  · simp [he]
  field_simp

lemma normalize (hb : Admissible x b) (hu : u ≠ 0) (hn : 1 ≤ n) :
    ∃ (y d : Fin n → ℝ) (v : Fin n → ℂ), Normal y d v ∧
        ‖hilbertSum y v‖ = ‖hilbertSum x u‖ / W b u := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨k,_,hk⟩ := exists_max_image univ b univ_nonempty
  have hw := W_pos hb hu
  have hB := hb.pos k
  let q := Real.sqrt (b k * W b u)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q^2 = b k * W b u := Real.sq_sqrt (by positivity)
  refine ⟨fun i => (x i-x k)/b k,fun i => b i / b k,fun i => u i / (q:ℂ),
    ⟨⟨fun i => div_pos (hb.pos i) hB,?_⟩,fun i => (div_le_one hB).mpr (hk i (mem_univ _)),
      ⟨k,div_self hB.ne',by simp⟩,?_⟩,?_⟩
  · intro i j hij
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hB]
    exact div_le_div_of_nonneg_right (hb.sep i j hij) hB.le
  · calc
      _ = (1/W b u) * W b u := by
        conv_rhs => rhs; unfold W weight
        rw [W,weight,mul_sum]
        apply sum_congr rfl
        intro i _
        have hi := hb.pos i
        simp only [mass,Complex.normSq_eq_norm_sq,norm_div,Complex.norm_real,Real.norm_eq_abs,
          abs_of_pos hq,div_pow,hq']
        field_simp
      _ = 1 := by field_simp
  · rw [homogeneous hB hq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
      hq']
    field_simp

variable (h : Normal x b u)

lemma Normal.mass (h : Normal x b u) (i : Fin n) : ‖u i‖^2 ≤ b i := by
  have hs := single_le_sum (f := fun j => WeightedHilbert.mass u j / b j)
    (fun j _ => div_nonneg (mass_nonneg u j) (h.adm.pos j).le) (mem_univ i)
  have hu := hs.trans_eq h.wt
  simpa only [WeightedHilbert.mass,Complex.normSq_eq_norm_sq] using (div_le_one (h.adm.pos i)).mp hu

lemma Normal.radius (h : Normal x b u) (i : Fin n) : ‖u i‖ ≤ 1 := by
  nlinarith only [(h.mass i).trans (h.cap i)]

lemma Normal.step (h : Normal x b u) (hδ : 0 < δ) {i j : Fin n}
    (he : δ < ‖term x u i j‖) : δ^2*b i ≤ b j ∧ δ*|x i-x j| ≤ 1 := by
  have hij : i ≠ j := by
    rintro rfl
    simp [term] at he
    exact hδ.not_gt he
  have hi := h.adm.pos i
  have hd := h.adm.sep i j hij
  simp only [term,norm_div,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs] at he
  rw [lt_div_iff₀ (hi.trans_le hd)] at he
  constructor
  · have he' := (mul_le_mul_of_nonneg_left hd hδ.le).trans he.le
    have he'' := pow_le_pow_left₀ (by positivity) he' 2
    rw [mul_pow,mul_pow] at he''
    have h₀ := mul_le_mul (h.mass i) (h.mass j) (sq_nonneg _) hi.le
    apply (mul_le_mul_iff_right₀ hi).mp
    linarith only [he'',h₀]
  exact he.le.trans (mul_le_one₀ (h.radius i) (norm_nonneg _) (h.radius j))

def region (x b : Fin n → ℝ) (δ : ℝ) (k : ℕ) : Finset (Fin n) :=
  univ.filter fun i => (δ^2)^k ≤ b i ∧ δ * |x i| ≤ k

lemma reach (h : Normal x b u) (hn : 2 ≤ n) (hδ : 0 < δ) (hq : δ ≤ 1)
    (he : finiteConstant (n-1) * W b u + 2*n^2*δ < ‖hilbertSum x u‖) (k : ℕ) :
    region x b δ k = univ ∨ k < (region x b δ k).card := by
  have h₁ : δ^2 ≤ 1 := pow_le_one₀ hδ.le hq
  induction k with
  | zero =>
    obtain ⟨i,hb,hx⟩ := h.origin
    exact Or.inr (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by simp [hb,hx]⟩⟩)
  | succ k ih =>
    have hs : region x b δ k ⊆ region x b δ (k+1) := by
      intro i hi
      obtain ⟨_,h₀,h₂⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_univ _,(pow_le_pow_of_le_one (sq_nonneg _) h₁ (Nat.le_succ k)).trans h₀,
        h₂.trans (by simp)⟩
    by_cases hfull : region x b δ k = univ
    · rw [hfull] at hs; exact Or.inl (univ_subset_iff.mp hs)
    have hk := ih.resolve_left hfull
    have hn' : (region x b δ k).card < n := by
      simpa using (card_lt_iff_ne_univ _).mpr hfull
    obtain ⟨i,hi,j,hj,hg⟩ := across h.adm hn hδ he _ (by omega) hn'
    obtain ⟨h₁,h₂⟩ := h.step hδ hg
    obtain ⟨_,hb,hx⟩ := mem_filter.mp hi
    have hx' : δ * |x j| ≤ ↑(k+1 : ℕ) := by
      have ha := abs_sub_le (x j) (x i) 0
      rw [sub_zero,sub_zero,abs_sub_comm (x j) (x i)] at ha
      push_cast
      linarith only [mul_le_mul_of_nonneg_left ha hδ.le,hx,h₂]
    have hm : j ∈ region x b δ (k+1) := by
      refine mem_filter.mpr ⟨mem_univ _,?_,hx'⟩
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans h₁
    have hc := card_lt_card ((ssubset_iff_of_subset hs).mpr ⟨j,hm,hj⟩)
    exact Or.inr (by omega)

end WeightedHilbert.FixedSize
