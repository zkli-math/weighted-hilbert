import WeightedHilbert.CircleCharge

/-!
# Summing the cut cost over the copies
-/
noncomputable section
open Finset Real ComplexConjugate
open scoped Classical
namespace WeightedHilbert.Sieve.Lift
open Dirichlet
variable {ι : Type} [Fintype ι] {x b : ι → ℝ} {m n : ℕ} {a τ A : ℝ}

def Safe (x b : ι → ℝ) (a : ℝ) := ∀ i, 2*b i ≤ ‖1-unit (x i-a)‖

omit [Fintype ι] in
lemma safe_cut (hb : Circular x b) (i : ι) : Safe x b (x i + b i/2) := by
  intro j
  have h := (chord_bound (half_pos (hb.pos j)) (cut hb i j)).1
  linarith only [h]

omit [Fintype ι] in
lemma avoids_cut (hb : Circular x b) (ha : Safe x b a) (z : ι × Fin m) :
    unit (spread x a m z) ≠ 1 := by
  apply avoids (x := x z.1-a) (l := z.2)
  intro he
  have h := ha z.1
  rw [he,sub_self,norm_zero] at h
  linarith [hb.pos z.1]

def factor (m : ℕ) : ℝ := (m:ℝ)^2/π + m + m*√(m:ℝ)

omit [Fintype ι] in
lemma sum_charge (hb : Circular x b) (ha : Safe x b a) (hm : 0 < m) (i : ι) :
    (∑ l : Fin m, charge (spread x a m) (rad b m) (i,l)) ≤ factor m/b i := by
  have he (l : Fin m) : charge (spread x a m) (rad b m) (i,l) =
      1/(π*(b i/m))+1+2/‖1-root (x i-a) l‖ := rfl
  simp_rw [he]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply (add_le_add le_rfl (cut_sum (hb.pos i) (ha i) hm)).trans
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  have hv := (le_div_iff₀ (hb.pos i)).mpr (show (m:ℝ)*b i ≤ m by
    simpa using mul_le_mul_of_nonneg_left (hb.unit i) hp.le)
  unfold factor
  rw [add_div,add_div,mul_add,mul_one]
  refine add_le_add (add_le_add (le_of_eq ?_) hv) le_rfl
  field_simp [hb.pos i]

lemma cost_bound (hb : Circular x b) (ha : Safe x b a) (hm : 0 < m) (u : ι → ℂ) :
    W (radius (spread x a m) (rad b m)) (vector (spread x a m) (repeatValues u m))
    ≤ factor m * W b u := by
  rw [project_W (spread_circular hb a hm) (avoids_cut hb ha),
    Fintype.sum_prod_type,W,weight,mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  change (∑ l : Fin m, charge (spread x a m) (rad b m) (i,l) * mass u i) ≤ _
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (sum_charge hb ha hm i) (mass_nonneg u i)).trans_eq
    (by ring)

open Rate FixedSize in
lemma repeated_bound (hb : Circular x b) (i : ι) (hm : 0 < m) (u : ι → ℂ) :
    (m:ℝ)^2*(2*remainder x u) + m*(m-1:ℝ)*total u ≤
    finiteConstant (m * Fintype.card ι) * (factor m * W b u) := by
  let a := x i + b i/2
  have ha : Safe x b a := safe_cut hb i
  have hh := spread_circular hb a hm
  have hc := avoids_cut (m := m) hb ha
  have hpos := Fintype.card_pos_iff.mpr (Nonempty.intro i)
  have hs : 1 ≤ m*Fintype.card ι := Nat.mul_pos hm hpos
  have hw := small_bound (projection hh hc) (vector (spread x a m) (repeatValues u m)) hs
    (by simp [mul_comm])
  rw [norm_hilbertSum,project_H hh hc,repeated hb] at hw
  exact ((le_abs_self _).trans hw).trans
    (mul_le_mul_of_nonneg_left (cost_bound hb ha hm u) (nonneg hs))

end WeightedHilbert.Sieve.Lift
