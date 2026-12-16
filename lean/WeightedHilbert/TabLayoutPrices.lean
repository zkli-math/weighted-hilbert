import WeightedHilbert.TabLayoutBase
import WeightedHilbert.TabRawRows
import WeightedHilbert.TabPointReduction

/-!
# Soundness of the fixed comparisons in the table

The three integral tests use the same upper cost at y=1. The first
passage uses the unmodified profile at one half, even when the table
raises the profile on the short initial interval.
-/
noncomputable section
namespace WeightedHilbert.Tab.Layout
open Strings Stopping

structure Checked (d : Layout) (mesh : List ℕ) (K L : ℕ → List ℕ) (J : D4Values) : Prop where
  data : d.Coherent
  steps : d.StepData mesh K L
  atOne : d.AtOne mesh K J
  points : D4Points d.toD4Input (d.row mesh K L) (fun i => d.rev[i]!)

variable {d : Layout} {mesh : List ℕ} {K L : ℕ → List ℕ}
  {J : D4Values} {i j : ℕ}

theorem Checked.valid (h : d.Checked mesh K L J) (hi : i < d.rows.size) :
    (d.row mesh K L i).Valid (knots d.X) :=
  h.steps.valid hi (h.data.rows i hi)

def target (d : Layout) (mesh : List ℕ) (K L : ℕ → List ℕ) (j : ℕ) : ℝ → ℝ → ℝ :=
  (d.row mesh K L j).target (d.row mesh K L d.rev[j]!)

theorem Checked.first_le (h : d.Checked mesh K L J) (hj : j < d.rows.size) :
    d.target mesh K L j 1 1 ≤ (d.firstCost J j:ℝ)/(10^13*2^74) := by
  have hv := line_half (h.data.rows j hj)
  rw [Array.getLast!_toList] at hv
  simp only [target,Row.target,upper,one_mul,sub_self,zero_div,zero_mul,sub_zero,
    Row.ray,row,firstCost,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  rw [liftP_right _ (y := 1) (by norm_num),show (1:ℝ)/(1+1) = 1/2 by norm_num,hv]
  linarith only [h.atOne j hj]

private theorem Checked.fixed {p : ℝ} (h : d.Checked mesh K L J)
    (hj : j < d.rows.size) (hp : 0 ≤ p)
    (hc : (1-ell p/ell ρ)*(d.A[i]!:ℝ)+(ell p/ell ρ)*(d.C[i]!:ℝ)+
      p*((d.firstCost J j:ℝ)/2^74) ≤ (d.price[i]!:ℝ)) :
    Fixed (d.row mesh K L i) (d.target mesh K L j) p := by
  simp only [Fixed,row]
  linarith only [hc,mul_le_mul_of_nonneg_left (h.first_le hj) hp]

theorem Checked.fee_one (h : d.Checked mesh K L J)
    (hj : j < d.rows.size) (hf : d.feeOne i (d.firstCost J j) = true) :
    Fixed (d.row mesh K L i) (d.target mesh K L j) 1 := by
  refine h.fixed hj zero_le_one ?_
  have hh : (d.firstCost J j:ℝ) ≤ ((d.price[i]!:ℝ)-d.A[i]!) * 2^74 := by
    unfold feeOne at hf
    exact_mod_cast of_decide_eq_true hf
  norm_num [ell]
  linarith only [hh]

theorem Checked.fee_rho (h : d.Checked mesh K L J)
    (hj : j < d.rows.size) (hf : d.feeRho i (d.firstCost J j) = true) :
    Fixed (d.row mesh K L i) (d.target mesh K L j) ρ := by
  refine h.fixed hj rho_pos.le ?_
  have hh : 23*(d.firstCost J j:ℝ) ≤ 32*((d.price[i]!:ℝ)-d.C[i]!) * 2^74 := by
    unfold feeRho at hf
    exact_mod_cast of_decide_eq_true hf
  norm_num [ell,ρ]
  linarith only [hh]

theorem Checked.fee_eta (h : d.Checked mesh K L J)
    (hj : j < d.rows.size) (hf : d.feeEta i (d.firstCost J j) = true) :
    Fixed (d.row mesh K L i) (d.target mesh K L j) η := by
  refine h.fixed hj eta_pos.le ?_
  have hh : 15*135*(d.firstCost J j:ℝ) ≤
      16*(135*(d.price[i]!:ℝ)-112*d.A[i]!-23*d.C[i]!) * 2^74 := by
    unfold feeEta at hf
    exact_mod_cast of_decide_eq_true hf
  norm_num [ell,ρ,η]
  linarith only [hh]

theorem Checked.budget_zero (h : d.Checked mesh K L J)
    (hj : j < d.rows.size) (hf : d.capCheck 0 (d.firstCost J j) = true) :
    σ * d.target mesh K L j 1 1 ≤ d.ends.M 1 := by
  have hh : 3*(d.firstCost J j:ℝ) ≤ 16*2^74*(d.M[1]!:ℝ) := by
    unfold capCheck at hf
    exact_mod_cast (of_decide_eq_true hf).1 rfl
  change 3/16 * _ ≤ (d.M[1]!:ℝ)/10^13
  norm_num at hh ⊢
  linarith only [hh,h.first_le hj]

theorem Checked.budget_two (h : d.Checked mesh K L J)
    (hj : j < d.rows.size) (hf : d.capCheck 2 (d.firstCost J j) = true) :
    ρ * d.target mesh K L j 1 1 ≤ d.ends.M 3 := by
  have hh : 23*(d.firstCost J j:ℝ) ≤ 32*2^74*(d.M[3]!:ℝ) := by
    unfold capCheck at hf
    exact_mod_cast (of_decide_eq_true hf).2 rfl
  change 23/32 * _ ≤ (d.M[3]!:ℝ)/10^13
  norm_num at hh ⊢
  linarith only [hh,h.first_le hj]

end WeightedHilbert.Tab.Layout
