import WeightedHilbert.TabPass

/-!
# The two fixed comparisons

Multiplication by the positive quantity p·ell(ρ) yields a quadratic
whose leading coefficient is nonnegative. This avoids assuming any
ordering of the two rounded stopping estimates.
-/
noncomputable section
open Set
namespace WeightedHilbert.Tab
open Strings Stopping

private theorem quadratic_between {a b c l h p : ℝ} (hc : 0 ≤ c)
    (hl : a+b*l+c*l^2 ≤ 0) (hh : a+b*h+c*h^2 ≤ 0)
    (hp : p ∈ Icc l h) : a+b*p+c*p^2 ≤ 0 := by
  rcases hp.1.eq_or_lt with e|e
  · simpa only [e] using hl
  have hpos := sub_pos.mpr (e.trans_le hp.2)
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.2) hl
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.1) hh
  have h₃ := mul_nonneg (mul_nonneg (mul_nonneg hpos.le (sub_nonneg.mpr hp.2))
    (sub_nonneg.mpr hp.1)) hc
  apply nonpos_of_mul_nonpos_right _ hpos
  linarith only [h₁,h₂,h₃]

variable {s t tb : Row} {U : ℝ → ℝ → ℝ} {X : Set ℝ} {l h p : ℝ}

private theorem fixed_iff (s : Row) (U : ℝ → ℝ → ℝ) (hp : 0 < p) :
    Fixed s U p ↔
      (s.C-s.A) + (ell ρ*(s.A-s.T)-(s.C-s.A))*p + (ell ρ*U 1 1)*p^2 ≤ 0 := by
  have he := ell_rho_pos
  rw [Fixed,← sub_nonpos,← mul_le_mul_iff_right₀ (mul_pos hp he),mul_zero]
  apply iff_of_eq
  congr 1
  rw [show ell p = 1/p-1 from rfl]
  field_simp
  ring

theorem Fixed.between (hl : Fixed s U l) (hh : Fixed s U h) (hu : 0 ≤ U 1 1)
    (hl₀ : 0 < l) (hp : p ∈ Icc l h) : Fixed s U p :=
  (fixed_iff _ _ (hl₀.trans_le hp.1)).mpr
    (quadratic_between (mul_nonneg ell_rho_pos.le hu) ((fixed_iff _ _ hl₀).mp hl)
      ((fixed_iff _ _ ((hl₀.trans_le hp.1).trans_le hp.2)).mp hh) hp)

theorem Fixed.first (hf : Fixed s (t.target tb) p) (hs : s.Valid X)
    (hb : tb.Valid X) (hp : p ∈ Icc ρ 1) :
    First s.ray t.ray tb.ray p 1 := by
  unfold First
  rw [← hb.target_one _ zero_lt_one]
  exact (add_le_add_right (hs.stopping hp) _).trans hf

theorem Forward.first (hf : Forward s (t.target tb) l h)
    (hs : s.Valid X) (ht : t.Valid X) (hb : tb.Valid X)
    (hl : ρ ≤ l) (hh : h ≤ 1) (hp : p ∈ Icc l h) :
    First s.ray t.ray tb.ray p 1 :=
  (hf.left.between hf.right (ht.target_nonneg hb) (rho_pos.trans_le hl) hp).first hs hb
    ⟨hl.trans hp.1,hp.2.trans hh⟩

theorem Back.first_test (hb : Back X s.P (t.target tb) (s.T-s.A) l h)
    (hs : s.Valid X) (htb : tb.Valid X) (hp : p ∈ Icc l h) (hp₀ : 0 < p) (hh : h ≤ 1) :
    First s.ray t.ray tb.ray 1 p := by
  unfold First
  rw [s.one_charge,one_mul,← htb.target_first t hp₀]
  have hu := hb.first p ⟨hp₀,hp.2.trans hh⟩ hp.1 hp.2
  change charge s.K + _ ≤ s.T
  linarith only [hs.chargeK,hu]

end WeightedHilbert.Tab
