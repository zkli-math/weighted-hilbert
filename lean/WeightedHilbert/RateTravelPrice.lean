import WeightedHilbert.Verification

/-!
# The cubic saving at a regular entrance

Only the price used as the receiving bound is increased. The replacement
adds exactly δ y³ to B, so that the existing slide and rescaling arguments
apply without changing the sending ray or either density.
-/
noncomputable section
open Set MeasureTheory
namespace WeightedHilbert.RateTravel
open Strings Stopping Regular RegularChanges RegularEntrance Boundary

variable {n : ℕ} {m : Fin n → ℝ} {a D δ y : ℝ} {s t tb : Ray}

def raise (t : Ray) (δ : ℝ) : Ray :=
  { t with P := fun z => t.P z + δ*z^3/(1-z)^4 }

@[simp] lemma raise_zero (t : Ray) : raise t 0 = t := by simp [raise]

lemma raise_good {p : ℝ} (h : Good t p) (hδ : 0 ≤ δ) : Good (raise t δ) p := by
  refine { h with P_pos := ?_ }
  intro z hz
  exact add_pos_of_pos_of_nonneg (h.P_pos z hz)
    (div_nonneg (mul_nonneg hδ (pow_nonneg hz.1 _)) (by positivity))

lemma raise_B (t tb : Ray) (δ q : ℝ) (hy : 0 < y) :
    B (raise t δ) tb y q = B t tb y q + δ * y^3 := by
  have he : 1-y/(1+y) = 1/(1+y) := by field_simp; ring
  rw [B,B]
  change y * J t tb y q + 1 / (1+y) *
    (t.P (y/(1+y)) + δ * (y/(1+y))^3 / (1-y/(1+y))^4) = _
  rw [he,mul_add,add_assoc]
  congr 1
  field_simp

/-- Uniform over lengths 33 to 55 for the given test point. -/
def margin (a : ℝ) := min 1 ((factor a - 1)/100)

theorem margin_pos (ha : TestPoint a) : 0 < margin a := by
  have h : 1 < factor a :=
    (one_lt_div Tab.D₀_pos).mpr (lt_of_lt_of_le (by norm_num [Tab.D₀]) (location ha).1)
  exact lt_min zero_lt_one (div_pos (sub_pos.mpr h) (by norm_num))

private lemma lower_price (hn : n ≤ 55) (ha : TestPoint a) (hm : ∀ i, 0 < m i)
    (i : Fin n) (hi : i.val = 0) (hy : y ∈ Ioc (0 : ℝ) 1) :
    1/100 ≤ B (ray m (2*Real.pi*a) i) (ray m (2*Real.pi*a) i.rev) y 1 := by
  rw [unroll m _ i hi hy.1]
  have hpos := hy.1
  refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (J₀_nonneg hm j _))
  have hn' : (n:ℝ) ≤ 55 := by exact_mod_cast hn
  apply (le_div_iff₀ (by positivity : 0 < 1 + n*y)).mpr
  linarith only [(location ha).1, mul_le_mul hn' hy.2 hy.1.le (by norm_num)]

private lemma le_scaled (ha : TestPoint a) (hy : y ∈ Ioc (0 : ℝ) 1)
    (hp : 1/100 ≤ B t tb y 1) :
    B (raise t (margin a)) tb y 1 ≤ factor a * B t tb y 1 := by
  rw [raise_B t tb _ _ hy.1]
  have hm := mul_le_of_le_one_right (margin_pos ha).le (show y^3 ≤ 1 from pow_le_one₀ hy.1.le hy.2)
  have hf := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr (one_le ha))
  linarith only [hf, hm.trans (min_le_right 1 ((factor a-1)/100))]

theorem regular_margin (hn : n ≤ 55) (ha : TestPoint a) (hm : ∀ i, 0 < m i)
    (he : Tab.EndValid raw (Tab.knots Tab.Data.X)) (i : Fin n) (hi : i.val = 0)
    (hb : BroadEntry raw (ray m (2*Real.pi*a) i) (ray m (2*Real.pi*a) i.rev))
    (hs : ∀ y ∈ Ioc (0 : ℝ) (1/200),
      (1-y) * B (raise (ray m (2*Real.pi*a) i) (margin a)) (ray m (2*Real.pi*a) i.rev) y 1 ≤
        2*Real.pi*a) :
    RegularEntry (actual a) (raise (ray m (2*Real.pi*a) i) (margin a))
      (ray m (2*Real.pi*a) i.rev) := by
  have scale := fun y (hy : y ∈ Ioc (0 : ℝ) 1) =>
    le_scaled ha hy (lower_price hn ha hm i hi hy)
  have hf := zero_le_one.trans (one_le ha)
  constructor
  · rw [mul_comm]
    refine (mul_le_mul_of_nonneg_right (scale 1 ⟨zero_lt_one,le_rfl⟩) sigma_pos.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ sigma_pos).mp hb.1) hf
  intro y hy
  rcases le_total y (1/200) with h|h
  · exact (small_entry_iff (lift a) ⟨hy.1,h⟩).mpr (hs y ⟨hy.1,h⟩)
  have hd : 0 < 1-(1-σ)*y := by unfold σ; linarith only [hy.2]
  have hw : w σ y ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (mul_nonneg sigma_pos.le hy.1.le) hd.le, (div_le_one hd).mpr ?_⟩
    linarith only [hy.2]
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right (scale y hy) hd.le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (((le_div_iff₀ hd).mp (hb.2 y ⟨h,hy.2⟩)).trans
    ((he.profile 1).le_lift (decide ((1 : Label) = 1)) hw)) hf

/-- These are the ordinary rows together with a stronger receiving test
whenever a string begins. Reflection gives the test at the other end. -/
def Enhanced (E : Ends) (c δ : ℝ) : Prop :=
  ∀ n : ℕ, 33 ≤ n → n ≤ 55 → ∃ r : Fin n → Ray, RegularRows E c r ∧
    ∀ i : Fin n, i.val = 0 → RegularEntry E (raise (r i) δ) (r i.rev)

lemma Enhanced.basic {E : Ends} {c : ℝ} (h : Enhanced E c δ) : RegularCertificate E c := by
  intro n hn hn'
  obtain ⟨r,hr,_⟩ := h n hn hn'
  exact ⟨r,hr⟩

open RegularGrid

theorem enhanced_of_checks {k : ℕ} {f : Tab.Data.Files}
    (ha : TestPoint a) (hr : Regular.verify k = true) (ht : Tab.Data.verify f = true) :
    Enhanced (actual a) (envelope a) (margin a) := by
  obtain ⟨he,hl,_⟩ := Tab.Data.sound ht ha
  intro n hn hn'
  simp only [Regular.verify,Bool.and_eq_true,List.all_eq_true] at hr
  obtain ⟨hs,hr⟩ := hr
  have hv := hr n (by rw [List.mem_range'_1]; omega)
  simp only [checkLength,RegularMoment.produce_eq,Bool.and_eq_true] at hv
  obtain ⟨hrows,hc⟩ := hv
  obtain ⟨u,hu,_⟩ := Q_solve hn hn' ha
  have hmax := phase_max_of_solution (Q_bound hn hn' ha) (Q_cauchy hu)
  have hm := Q_masses_pos hn hn' ha hu
  have hb := Q_masses hn hn' ha hu
  have href := Q_symmetry hn hn' ha hu
  obtain ⟨hsmooth,hbroad⟩ := sweep_checked (raw := raw)
    hn' hmax hm href hb (contains_D ha) hrows hs hc limit_le (price_bound hl)
  have rows := rows_checked hn hn' ha hu hm
    (Boundary.common ha he) (reserve ha) (fun z hz => he.le_scaled (one_le ha) 1 hz)
    (lift a) hsmooth hbroad
  refine ⟨_,⟨rows.good,rows.slope,fun i => (rows.budget i).trans
      (mul_le_mul_of_nonneg_left (ha.level_le n) (by positivity)),rows.last,rows.entry,rows.next⟩,?_⟩
  intro i hi
  refine regular_margin hn' ha hm he i hi (hbroad i hi) ?_
  intro y hy
  rw [raise_B _ _ _ _ hy.1]
  exact Exterior.entry hn hn' ha hu i hi hy (min_le_left _ _)

end WeightedHilbert.RateTravel
