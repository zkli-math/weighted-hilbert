import WeightedHilbert.ProfileProb

/-!
# Comparing the coefficients in the two-site error

The constants here are only for the proof of a uniform stability estimate.
They have no bearing on the sharp constant.
-/
noncomputable section
open Set
namespace WeightedHilbert.Profile
open Strings

variable {p q t δ A B d e P Q s u w : ℝ}

structure Sizes (δ A B d e : ℝ) : Prop where
  up : A ∈ Icc (1:ℝ) 1541
  down : B ∈ Icc (1:ℝ) 1541
  dsize : d ∈ Icc (3:ℝ) 78
  esize : e ∈ Icc (3:ℝ) 78
  change : |A-B| ≤ 12400*δ

lemma mass_div {u t : ℝ} (hu : 3 < u ∧ u < 7)
    (ht : t ∈ Icc (3/10 : ℝ) (3/4)) :
    u/t^2 ∈ Icc (3:ℝ) 78 := by
  have hp : 0 < t^2 := sq_pos_of_pos (lt_of_lt_of_le (by norm_num) ht.1)
  rw [mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
  have hl : 9/100 ≤ t^2 := by nlinarith only [ht.1]
  have hh : t^2 ≤ 9/16 := by nlinarith only [ht.1,ht.2]
  constructor <;> linarith only [hu.1,hu.2,hl,hh]

lemma size_bound {n : ℕ} (hn : n ≤ 55) {m : Fin n → ℝ} (hm : MassRange m)
    (i j : Fin n) (h : Tilt p q t δ) :
    Sizes δ (rest m i (t/p)) (rest m i (1-(1-t)/q)) (m i/(t/p)^2) (m j/((1-t)/q)^2) := by
  have hv : t/p ∈ Icc (0:ℝ) (1/2) :=
    ⟨by linarith only [h.v.1], by linarith only [h.v.2]⟩
  have hw : 1-(1-t)/q ∈ Icc (0:ℝ) (1/2) :=
    ⟨by linarith only [h.w.2], by linarith only [h.w.1]⟩
  refine ⟨⟨rest_low hm _ _,rest_high hm hn _ hv⟩,⟨rest_low hm _ _,rest_high hm hn _ hw⟩,
    mass_div (hm i) ⟨h.v.1,by linarith only [h.v.2]⟩,
    mass_div (hm j) ⟨by linarith only [h.w.1],h.w.2⟩,?_⟩
  exact (rest_change hm hn i hv hw).trans (by linarith only [h.displacement])

lemma factor_change (h : Tilt p q t δ) (g : Sizes δ A B d e) :
    |q*A-p*B| ≤ 30000*δ*(p*B) := by
  have hq := mul_le_mul_of_nonneg_left g.change h.pq.le
  have hq' := mul_le_of_le_one_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 12400) h.nonneg)
    h.backward.2
  have hh := mul_le_mul h.ratios g.down.2 (by linarith only [g.down.1]) h.nonneg
  have hb : (1:ℝ)/2 ≤ p*B := by
    have h₁ := h.forward.1
    unfold η at h₁
    linarith only [h₁,mul_le_mul_of_nonneg_left g.down.1 h.pp.le]
  rw [show q*A-p*B = q*(A-B)+(q-p)*B by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos h.pq,abs_of_pos (by linarith only [g.down.1] : 0 < B)]
  linarith only [hq,hq',hh,mul_le_mul_of_nonneg_left hb h.nonneg,h.nonneg]

lemma factor_lower (h : Tilt p q t δ) (g : Sizes δ A B d e)
    (he : Q^2 * (A+d) * q = d*e) : 1/200 ≤ Q^2 := by
  have hd : (0:ℝ) ≤ d := by linarith only [g.dsize.1]
  have h₁ := mul_le_mul g.dsize.1 g.esize.1 (by norm_num) hd
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add g.up.2 g.dsize.2) (sq_nonneg Q)
  have h₃ := mul_le_of_le_one_right (mul_nonneg (sq_nonneg Q)
    (add_nonneg (show 0 ≤ A by linarith only [g.up.1]) hd)) h.backward.2
  linarith only [he,h₁,h₂,h₃]

lemma factor_close (h : Tilt p q t δ) (g : Sizes δ A B d e)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (he : P^2*(p*B) = Q^2*(q*A)) :
    (P-Q)^2 ≤ 30000*δ*Q^2 := by
  have ht : (P-Q)^2 ≤ |P^2-Q^2| := by
    rcases le_total P Q with h'|h'
    · exact (show (P-Q)^2 ≤ -(P^2-Q^2) by
        nlinarith only [mul_le_mul_of_nonneg_left h' hP]).trans (neg_le_abs _)
    · exact (show (P-Q)^2 ≤ P^2-Q^2 by
        nlinarith only [mul_le_mul_of_nonneg_left h' hQ]).trans (le_abs_self _)
  have hb := mul_pos h.pp (show 0 < B by linarith only [g.down.1])
  apply ht.trans
  apply (mul_le_mul_iff_left₀ hb).mp
  rw [← abs_of_pos hb, ← abs_mul,sub_mul,he,← mul_sub,abs_mul,
    abs_of_nonneg (sq_nonneg Q),abs_of_pos hb]
  linarith only [mul_le_mul_of_nonneg_left (factor_change h g) (sq_nonneg Q)]

lemma scalar_bound {R : ℝ} (h₁ : 1/200 ≤ Q^2) (h₂ : (P-Q)^2 ≤ 30000*δ*Q^2)
    (hs : s^2 ≤ w) (hd : 0 ≤ δ) (hR : (P*s-Q*u)^2 ≤ 2*R) :
    (s-u)^2 ≤ 800*R + 60000*δ*w := by
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg s)
  have h₄ := mul_le_mul_of_nonneg_left hs (mul_nonneg hd (sq_nonneg Q))
  have h₅ := sq_nonneg ((P*s-Q*u)+(P-Q)*s)
  have h₆ : Q^2 * ((s-u)^2-60000*δ*w) ≤ 4*R := by
    linarith only [hR,h₃,h₄,h₅]
  rcases le_total ((s-u)^2) (60000*δ*w) with hl|hl
  · linarith only [hl,hR,sq_nonneg (P*s-Q*u)]
  · linarith only [h₆,mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hl)]

end WeightedHilbert.Profile
