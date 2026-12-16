import WeightedHilbert.RegularResidual

/-!
# Enclosing the masses of the exact solution

The loss from the residual to a coordinate is at most a factor
10⁶√55. We allow a larger margin than this in the final intervals.
Both the active and the nonactive linear systems use the exact parameter.
-/
noncomputable section
open ComplexConjugate
namespace WeightedHilbert.Regular

variable {n : ℕ} {a : ℝ}

namespace Approx

open Pencil

theorem mass_get (hn : 33 ≤ n) (hn' : n ≤ 55) (i : Fin n) :
    (massBoxes n)[i.val]! = seedBox (seed n)[i.val]! := by
  have he := massTest_valid hn hn'
  simp only [massTest,Bool.and_eq_true,decide_eq_true_eq] at he
  rw [massBoxes,getElem!_pos _ _ (by simp [he.1]),Array.getElem_map,
    getElem!_pos _ _ (by simp [he.1])]

theorem near_seed {w : Array GI} (i : Fin n) {x : ℝ}
    (hx : |x - mass (vector w) i| ≤ 1/10^15) : (seedBox w[i.val]!).Contains x := by
  let u := w[i.val]!
  have hm : mass (vector w) i =
      ((u.1*u.1 + u.2*u.2 : ℤ):ℝ) / ((unit*unit:ℤ):ℝ) := by
    simp only [mass,vector,Complex.normSq_apply,Int.cast_add,Int.cast_mul,u]
    ring
  have hr := Box.contains_rat (u.1*u.1 + u.2*u.2) (unit*unit)
    (by norm_num [unit])
  rw [← hm] at hr
  have hd : (Box.rat 1 (10^15)).Contains (1/10^15) := by
    convert Box.contains_rat 1 (10^15) (by norm_num) using 1
    norm_num
  have h := hr.add (hd.err_of_abs (y := x-mass (vector w) i)
    (by rwa [abs_of_pos (by norm_num : (0:ℝ)<1/10^15)]))
  rw [add_sub_cancel] at h
  exact h

theorem range (hn : 33 ≤ n) (hn' : n ≤ 55) (i : Fin n) {x : ℝ}
    (hx : (massBoxes n)[i.val]!.Contains x) : 3 < x ∧ x < 7 := by
  rw [mass_get hn hn' i] at hx
  obtain ⟨h₁,h₂⟩ := (row_checks hn hn' i).1
  have h₃ : Box.val (3*Box.S) = 3 := by
    rw [Box.val,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_right₀ _ Box.real_S_pos.ne']
  have h₇ : Box.val (7*Box.S) = 7 := by
    rw [Box.val,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_right₀ _ Box.real_S_pos.ne']
  exact ⟨h₃.symm.trans_lt ((Box.val_mono h₁).trans_le hx.1),
    (hx.2.trans_lt (Box.val_mono h₂)).trans_eq h₇⟩

theorem norm_seed (hn : 33 ≤ n) (hn' : n ≤ 55) (i : Fin n) :
    ‖vector (seed n) i‖ ≤ 3 := by
  have hs := near_seed (w := seed n) i (x := mass (vector (seed n)) i) (by norm_num)
  rw [← mass_get hn hn' i] at hs
  have h := (range hn hn' i hs).2
  rw [mass,Complex.normSq_eq_norm_sq] at h
  nlinarith only [h]

theorem endWeight_bounds (i : Fin n) : 0 ≤ endWeight n i ∧ endWeight n i ≤ 2 := by
  have h₁ : (1:ℝ) ≤ i.val + 1 := by simp
  have h₂ : (1:ℝ) ≤ n - (i.val : ℝ) := by
    have hi : (i.val : ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    linarith
  have h (b : ℝ) (hb : 1 ≤ b) : 1/b ≤ 1 :=
    (div_le_iff₀ (by linarith : 0 < b)).mpr (by linarith)
  unfold endWeight
  exact ⟨add_nonneg (by positivity) (one_div_nonneg.mpr (by linarith)),
    by linarith only [h _ h₁,h _ h₂]⟩

theorem change (h : TestPoint a) (i : Fin n) :
    |(regularLevel n a-a*endWeight n i) - (centerLevel n-c*endWeight n i)| ≤ 3/10^35 := by
  obtain ⟨hl,hr⟩ := endWeight_bounds i
  have hm := h.error n
  rw [show regularLevel n a-a*endWeight n i - (centerLevel n-c*endWeight n i) =
    (regularLevel n a-centerLevel n)-(a-c)*endWeight n i by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg hl]
  have hh := mul_le_mul h.location.le hr hl (by norm_num)
  rw [ε] at hm
  linarith only [hh,hm]

theorem actual_error (hn : 33 ≤ n) (hn' : n ≤ 55) (h : TestPoint a) (i : Fin n) :
    ‖(Q n a (regularLevel n a) (vector (seed n)) - 1) i‖ ≤ 1/10^26 := by
  let v : Fin n → ℂ := vector (seed n)
  let d := (regularLevel n a-a*endWeight n i) - (centerLevel n-c*endWeight n i)
  have he : (Q n a (regularLevel n a) v - 1) i = (Q n c (centerLevel n) v - 1) i + (d:ℂ)*v i := by
    simp only [Pi.sub_apply,Q_apply,d,Complex.ofReal_sub]
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have h₁ := mul_le_mul (change h i) (norm_seed hn hn' i) (norm_nonneg _) (by norm_num)
  exact (add_le_add (residual hn hn' i) h₁).trans (by norm_num)

end Approx

theorem Q_control (hn : 33 ≤ n) (hn' : n ≤ 55) (h : TestPoint a) (u : Fin n → ℂ) :
    (1/10^6)^2 * (∑ i, mass u i) ≤ ∑ i, mass (Q n a (regularLevel n a) u) i := by
  let v := Q n a (regularLevel n a) u
  let d : ℝ := 1/10^6
  have hs (i : Fin n) : 2*d*(conj (u i)*v i).re ≤ d^2 * mass u i + mass v i := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mass, Complex.normSq_apply]
    nlinarith only [sq_nonneg (d*(u i).re - (v i).re),sq_nonneg (d*(u i).im - (v i).im)]
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Complex.re_sum] at hu
  have hp := mul_le_mul_of_nonneg_left (Q_lower hn hn' h u) (by norm_num [d] : 0 ≤ 2*d)
  change d^2 * (∑ i, mass u i) ≤ ∑ i, mass v i
  change 2*d * (d * ∑ i, mass u i) ≤ 2*d * (∑ i, conj (u i)*v i).re at hp
  linarith only [hp,hu]

theorem Q_close (hn : 33 ≤ n) (hn' : n ≤ 55) (h : TestPoint a)
    {u : Fin n → ℂ} (hu : Q n a (regularLevel n a) u = 1) (i : Fin n) :
    ‖u i - Approx.vector (seed n) i‖ ≤ 1/10^18 := by
  let w : Fin n → ℂ := Approx.vector (seed n)
  have h₁ (j : Fin n) : mass (Q n a (regularLevel n a) (u-w)) j ≤ (1/10^26:ℝ)^2 := by
    rw [map_sub,hu,mass,Complex.normSq_eq_norm_sq,← neg_sub,Pi.neg_apply,norm_neg]
    exact pow_le_pow_left₀ (norm_nonneg _) (Approx.actual_error hn hn' h j) 2
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h₁ j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₂
  have h₃ := (Q_control hn hn' h (u-w)).trans h₂
  have h₄ := Finset.single_le_sum (f := mass (u-w)) (fun j _ => mass_nonneg _ j)
    (Finset.mem_univ i)
  rw [mass, Complex.normSq_eq_norm_sq, Pi.sub_apply] at h₄
  have h₅ : (n:ℝ) ≤ 55 := by exact_mod_cast hn'
  change ‖u i - w i‖ ≤ _
  nlinarith only [h₃,h₄,h₅]

/-- The mass of the exact solution belongs to its published box. -/
theorem Q_masses (hn : 33 ≤ n) (hn' : n ≤ 55) (h : TestPoint a)
    {u : Fin n → ℂ} (hu : Q n a (regularLevel n a) u = 1) (i : Fin n) :
    (massBoxes n)[i.val]!.Contains (mass u i) := by
  rw [Approx.mass_get hn hn' i]
  apply Approx.near_seed
  rw [mass,mass,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    sq_sub_sq, abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hd := (abs_norm_sub_norm_le _ _).trans (Q_close hn hn' h hu i)
  have hb := Approx.norm_seed hn hn' i
  have ht : ‖u i‖ + ‖Approx.vector (seed n) i‖ ≤ 7 := by
    linarith [(abs_le.mp hd).2]
  exact (mul_le_mul ht hd (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem Q_masses_pos (hn : 33 ≤ n) (hn' : n ≤ 55) (h : TestPoint a)
    {u : Fin n → ℂ} (hu : Q n a (regularLevel n a) u = 1) (i : Fin n) : 0 < mass u i :=
  lt_trans (by norm_num) (Approx.range hn hn' i (Q_masses hn hn' h hu i)).1

end WeightedHilbert.Regular
