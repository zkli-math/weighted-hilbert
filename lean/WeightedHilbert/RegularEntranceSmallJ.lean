import WeightedHilbert.RegularEntranceCancel

/-!
# The cubic upper bound on J

The calculation by moments. After subtraction of the paired leading terms, the only
possible excess occurs on the far side of the moving endpoint. The two
inverse powers there integrate to the coefficient 20/3.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.RegularEntrance
open Stopping Regular

variable {n : ℕ} {m : Fin n → ℝ} {y : ℝ}

private def extra (a y : ℝ) : ℝ → ℝ :=
  (Ici (1/(2*y))).indicator (fun v => a/v^4 + (2*y*a)/v^3)

private lemma extra_integral (a : ℝ) (hy : 0 < y) :
    IntegrableOn (extra a y) (Ioi 0) ∧
    (∫ v in Ioi (0 : ℝ), extra a y v) = 20/3 * a * y^3 := by
  have hx : 0 < 1/(2*y) := by positivity
  obtain ⟨h₁, e₁⟩ := pole_tail 2 hx a
  obtain ⟨h₂, e₂⟩ := pole_tail 1 hx (2*y*a)
  have h : IntegrableOn (fun v => a/v^4 + (2*y*a)/v^3) (Ici (1/(2*y))) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (h₁.add h₂)
  constructor
  · exact (h.integrable_indicator measurableSet_Ici).integrableOn
  · rw [extra, setIntegral_indicator measurableSet_Ici,
      inter_eq_self_of_subset_right (show Ici (1/(2*y)) ⊆ Ioi 0 from fun _ hv => hx.trans_le hv),
      integral_Ici_eq_integral_Ioi, integral_add h₁ h₂, e₁, e₂]
    norm_num
    field_simp
    ring

private def Jfun (m : Fin n → ℝ) (i : Fin n) (y v : ℝ) : ℝ :=
  K m i v / (1+y*v)^2 +
    (Ioo 0 (1/(2*y))).indicator (fun t => K m i.rev t / (1-y*t)^2) v

private lemma Jfun_integral (hi : ∀ i, IntegrableOn (K m i) (Ioi 0))
    (i : Fin n) (hy : 0 < y) :
    IntegrableOn (Jfun m i y) (Ioi 0) ∧
    (∫ v in Ioi (0 : ℝ), Jfun m i y v) = J₀ m i y := by
  have hf := forward_int (hi i) hy.le
  have hb := ((backward_int (hi i.rev) hy).integrable_indicator measurableSet_Ioo).integrableOn
    (s := Ioi (0 : ℝ))
  refine ⟨hf.add hb, ?_⟩
  unfold Jfun J₀
  rw [integral_add hf hb, setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right Ioo_subset_Ioi_self]

private def remainder (m : Fin n → ℝ) (i : Fin n) (y v : ℝ) : ℝ :=
  Jfun m i y v - (K m i v + K m i.rev v) - 2*y*diff m i v

private lemma remainder_eq (m : Fin n → ℝ) (i : Fin n) (hy : 0 < y)
    {v : ℝ} (hv : 0 < v) :
    remainder m i y v = plus (y*v) * K m i v + minus (y*v) * K m i.rev v := by
  have he : v ∈ Ioo 0 (1/(2*y)) ↔ y*v < 1/2 := by
    rw [mem_Ioo, lt_div_iff₀ (by positivity : 0 < 2*y)]
    constructor
    · exact fun h => by linarith [h.2]
    · exact fun h => ⟨hv, by linarith⟩
  unfold remainder Jfun plus minus diff
  by_cases h : y*v < 1/2
  · rw [indicator_of_mem (he.mpr h), if_pos h]
    ring
  · rw [indicator_of_notMem (mt he.mp h), if_neg h]
    ring

private lemma minus_loss {a b f v : ℝ} (hy : 0 < y) (hv : 0 < v)
    (h₁ : a/v^2 - b/v^4 ≤ f) (h₂ : f ≤ a/v^2) :
    minus (y*v) * f ≤ minus (y*v) * (a/v^2) + extra b y v := by
  have he : v ∈ Ici (1/(2*y)) ↔ 1/2 ≤ y*v := by
    rw [mem_Ici, div_le_iff₀ (by positivity : 0 < 2*y)]
    constructor <;> intro h <;> linarith
  rcases lt_or_ge (y*v) (1/2) with h|h
  · rw [extra, indicator_of_notMem (mt he.mp (not_le.mpr h)), add_zero]
    exact mul_le_mul_of_nonneg_left h₂ (minus_nonneg h)
  · rw [extra, indicator_of_mem (he.mpr h)]
    have hn : minus (y*v) = -1-2*(y*v) := by rw [minus, if_neg (not_lt.mpr h)]; ring
    rw [hn]
    refine (mul_le_mul_of_nonpos_left h₁ (by linarith : -1-2*(y*v) ≤ 0)).trans_eq ?_
    field_simp
    ring

private lemma remainder_le (hm : ∀ i, 0 < m i) (href : ∀ i, m i.rev = m i)
    (i : Fin n) (hy : 0 < y) {v : ℝ} (hv : 0 < v) :
    remainder m i y v ≤ m i * y^2 * pair (y*v) + extra (m i * ∑ j, m j) y v := by
  have hk := (tailK hm i hv).2.2
  have hr := tailK hm i.rev hv
  rw [href] at hr
  have hf := mul_le_mul_of_nonneg_left hk (plus_nonneg (mul_pos hy hv).le)
  have hb := minus_loss hy hv (hr.1.trans hr.2.1) hr.2.2
  rw [remainder_eq m i hy hv]
  refine (add_le_add hf hb).trans_eq ?_
  rw [← add_assoc, ← add_mul, pair]
  congr 1
  field_simp

/-- The analytic estimate is valid on the whole
positive half-line. Only its small-y part is needed for the entry test. -/
theorem smallJ (hm : ∀ i, 0 < m i) (href : ∀ i, m i.rev = m i)
    (hi : ∀ i, IntegrableOn (K m i) (Ioi 0)) (i : Fin n) (hy : 0 < y) :
    J₀ m i y ≤ moment m i + linear m i * y + 20/3 * m i * (∑ j, m j) * y^3 := by
  obtain ⟨hj, ej⟩ := Jfun_integral hi i hy
  obtain ⟨hc, ec⟩ := cancellation (m i) hy
  obtain ⟨hx, ex⟩ := extra_integral (m i * ∑ j, m j) hy
  have hb : IntegrableOn (fun v => K m i v + K m i.rev v) (Ioi 0) :=
    (hi i).add (hi i.rev)
  have hl := (diff_int hm href hi i).const_mul (2*y)
  have hs : IntegrableOn (fun v => Jfun m i y v - (K m i v + K m i.rev v)) (Ioi 0) := hj.sub hb
  have hr : IntegrableOn (remainder m i y) (Ioi 0) := (hj.sub hb).sub hl
  have h := setIntegral_mono_on hr (hc.add hx) measurableSet_Ioi
    (fun _ hv => remainder_le hm href i hy hv)
  unfold remainder at h
  simp only [Pi.add_apply, integral_sub hs hl, integral_sub hj hb, integral_add hc hx,
    ej, ec, ex, integral_const_mul] at h
  unfold moment linear
  linarith only [h]

end WeightedHilbert.RegularEntrance
