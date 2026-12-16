import WeightedHilbert.PairInteger

/-!
# The short forty-decimal lower bound

There is no dependency here on the solution of either linear system,
or on the six pivot comparisons. The proposed lists need only pass the
integer check.
-/

noncomputable section
namespace WeightedHilbert.Pair.Integer

private lemma force {w h x y d p q : ℝ} (hd : 0 < d) (hq : 0 < q)
    (hw : 0 < d*w) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : (p*(d*w)-q*(d*h))^2 < 4*(d*x)*(d*y)*q^2) :
    0 < w ∧ p/q < (h+2*Real.sqrt (x*y))/w := by
  have hp := pos_of_mul_pos_right hw hd.le
  have e : 4*(d*x)*(d*y)*q^2 = (q*d*(2*Real.sqrt (x*y)))^2 := by
    rw [mul_pow,mul_pow (2:ℝ), Real.sq_sqrt (by positivity)]
    ring
  rw [e] at ht
  have h₁ := lt_of_pow_lt_pow_left₀ (n := 2) (by positivity) ht
  have h₂ : p*w < q*(h+2*Real.sqrt (x*y)) := by
    apply lt_of_mul_lt_mul_left _ hd.le
    linarith only [h₁]
  rw [lt_div_iff₀ hp, div_mul_eq_mul_div, div_lt_iff₀ hq, mul_comm _ q]
  exact ⟨hp,h₂⟩

theorem lists :
    0 < W (vec 42 u) + W (vec 43 v) ∧ Pencil.L < value (vec 42 u) (vec 43 v) := by
  have hw : (0:ℝ) < WZ := by exact_mod_cast check.1
  have ht : ((target:ℝ)*WZ - scale*HZ)^2 < 4*(VZ:ℝ)*BZ*(scale:ℝ)^2 := by
    exact_mod_cast (show (target*WZ-scale*HZ)^2 < 4*VZ*BZ*scale^2 from check.2.2)
  rw [WZ, Int.cast_add, w_eq, w_eq, ← mul_add] at hw ht
  rw [HZ, VZ, BZ, Int.cast_add, Int.cast_add, Int.cast_add, h_eq divides42, h_eq divides43,
    d_eq divides42,d_eq divides43,b_eq divides42,b_eq divides43,← mul_add,← mul_add,
    ← mul_add] at ht
  have hc := force (show (0:ℝ) < D by norm_num [D]) (show (0:ℝ) < scale by norm_num [scale])
    hw (add_nonneg (diag_nonneg _) (diag_nonneg _)) (add_nonneg (B_nonneg _) (B_nonneg _)) ht
  simpa only [target,scale,Int.cast_pow,Int.cast_ofNat,Pencil.L,value,numerator] using hc

end WeightedHilbert.Pair.Integer

namespace WeightedHilbert

theorem two_vector_lower {c : ℝ} (hc : Works c) : Pencil.L < c :=
  Pair.Integer.lists.2.trans_le (Pair.lower Pair.Integer.lists.1 hc)

end WeightedHilbert
