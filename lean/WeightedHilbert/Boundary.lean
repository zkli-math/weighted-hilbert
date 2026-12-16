import Mathlib.Analysis.Real.Pi.Bounds
import WeightedHilbert.UpperReduction
import Arithmetic.RegularConstants
import WeightedHilbert.TabLift
import WeightedHilbert.TabLineQ
import WeightedHilbert.TabLineProfile
import WeightedHilbert.BoxReal

/-!
# Matching the boundary data

The same four functions and reserves are used for every length. The
reserve at label one is kept in exact rational form. At a small argument,
the lifted function multiplied by 1-z is exactly 2πa.
-/

noncomputable section
open Set
namespace WeightedHilbert.Boundary
open Strings Tab

def raw : Ends where
  Z i := line Data.X Data.Z[i.val]!.toList
  M i := (Data.M[i.val]! : ℝ)/10^13

def factor (a : ℝ) : ℝ := 2*Real.pi*a/D₀
def actual (a : ℝ) : Ends := scaleEnds (factor a) (liftEnds raw)

variable {a : ℝ}

theorem factor_eq (a : ℝ) : factor a * D₀ = 2*Real.pi*a :=
  div_mul_cancel₀ _ D₀_pos.ne'

theorem location (h : TestPoint a) :
    6060095720289551844/10^18 ≤ 2*Real.pi*a ∧
      2*Real.pi*a ≤ 6060095720289551845/10^18 := by
  obtain ⟨hl,hr⟩ := abs_lt.mp h.location
  have ht : (96449418949412209828:ℝ)/10^20 ≤ a := by
    unfold Pencil.c at hl
    linarith only [hl]
  have hu : a ≤ (96449418949412209829:ℝ)/10^20 := by
    unfold Pencil.c at hr
    linarith only [hr]
  have h₁ := mul_le_mul Real.pi_gt_d20.le ht (by norm_num) Real.pi_pos.le
  have h₂ := mul_le_mul Real.pi_lt_d20.le hu h.pos.le (by norm_num)
  constructor <;> linarith only [h₁,h₂]

theorem contains_D (h : TestPoint a) : Regular.DBox.Contains (2*Real.pi*a) := by
  have hl := (Box.contains_rat 6060095720289551844 (10^18) (by norm_num)).hull_left
    (Box.rat 6060095720289551845 (10^18))
  have hr := (Box.contains_rat 6060095720289551845 (10^18) (by norm_num)).hull_right
    (Box.rat 6060095720289551844 (10^18))
  refine ⟨hl.1.trans ?_, le_trans ?_ hr.2⟩
  · convert (location h).1 using 1
    norm_num
  · convert (location h).2 using 1
    norm_num

theorem one_le (h : TestPoint a) : 1 ≤ factor a :=
  (one_le_div D₀_pos).mpr (le_trans (by norm_num [D₀]) (location h).1)

theorem budget (h : TestPoint a) : factor a * T₀ ≤ Real.pi * tabLevel := by
  have he : factor a * T₀ = Real.pi * (2*a*T₀/D₀) := by unfold factor; ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  apply (div_le_iff₀ D₀_pos).mpr
  have hu := (abs_lt.mp h.location).2
  unfold Pencil.c at hu
  unfold T₀ tabLevel D₀
  linarith only [hu]

theorem M_eq : raw.M 1 / σ = 71072715801306/10^13 := by
  change ((106609073701959/8:ℚ):ℝ)/10^13/σ = _
  norm_num [σ]

theorem limit_le : Box.val Regular.limitOne.lo ≤ raw.M 1 / σ := by
  rw [M_eq]
  have ht := (Box.contains_rat 71072715801306 (10^13) (by norm_num)).1
  convert ht using 1
  norm_num

theorem reserve (h : TestPoint a) : raw.M 1 ≤ (actual a).M 1 := by
  apply le_mul_of_one_le_left _ (one_le h)
  have hp : 0 < raw.M 1 / σ := by rw [M_eq]; norm_num
  rw [lt_div_iff₀ sigma_pos,zero_mul] at hp
  exact hp.le

theorem common (h : TestPoint a) (hv : EndValid raw (knots Data.X)) :
    Common (actual a) (2*Real.pi*a) := by
  rw [← factor_eq a]
  exact hv.common (one_le h)

theorem lift (a : ℝ) (z : ℝ) (hz : z ∈ Icc (0:ℝ) (1/1000)) :
    (1-z)*(actual a).Z 1 z = 2*Real.pi*a := by
  have hn : 1-z ≠ 0 := by linarith [hz.2]
  simp only [actual,scaleEnds,liftEnds,liftP,decide_eq_true_eq, true_and, if_pos hz]
  rw [mul_left_comm,mul_div_cancel₀ _ hn,factor_eq]

end WeightedHilbert.Boundary
