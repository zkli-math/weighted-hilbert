import WeightedHilbert.BearingScalarProfile
import WeightedHilbert.RegularEntranceTail

/-!
# Uniform bounds on either passing profile

The integral of a single ray is bounded by the sum of the masses of
all the rays in the logarithmic reserve identity. For the moving cut
it is enough to have a bound on the ray beyond distance one half.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Bearing.Scalar
open Regular Mixture

variable {a μ : ℝ} {k : ℕ}

theorem a_le (hc : Crossing a μ) : a ≤ 1 := by
  have h := (abs_lt.mp hc.test.location).2
  unfold Pencil.c at h
  linarith

theorem D_bound (hc : Crossing a μ) : |D a| ≤ 8 := by
  have ha := hc.pos
  rw [D, abs_of_pos (by positivity)]
  nlinarith [a_le hc,Real.pi_lt_four,Real.pi_pos]

structure RayEst (f : ℝ → ℝ) : Prop where
  nn : ∀ v, 0 < v → 0 ≤ f v
  bound : ∀ v, 1/2 ≤ v → f v ≤ 28
  int : IntegrableOn f (Ioi 0)
  total : (∫ v in Ioi (0:ℝ), f v) ≤ 400

theorem rayEst (hc : Crossing a μ) (hk : k = 42 ∨ k = 43) (i : Fin k) :
    RayEst (K (mass (vector k a)) i) := by
  have hm := profile_pos hc hk
  have hmax := profile_max hc hk
  have hi := K_int hmax hm
  have hn (j : Fin k) : 0 ≤ ∫ v in Ioi (0:ℝ), K (mass (vector k a)) j v :=
    setIntegral_nonneg measurableSet_Ioi (fun _ hv => (K_pos hm j hv).le)
  refine ⟨fun _ hv => (K_pos hm i hv).le, ?_,hi i,?_⟩
  · intro v hv
    have hv' : 0 < v := by linarith
    refine (RegularEntrance.tailK hm i hv').2.2.trans ?_
    rw [div_le_iff₀ (sq_pos_of_pos hv')]
    nlinarith [(profile_bounds hc hk i).2]
  · have hmom (j : Fin k) : 0 ≤ moment (mass (vector k a)) j := by
      rw [moment, integral_add (hi j) (hi j.rev)]
      exact add_nonneg (hn _) (hn _)
    have h1 := Finset.single_le_sum (s := Finset.univ)
      (fun j _ => hmom j) (Finset.mem_univ i)
    rw [moment, integral_add (hi i) (hi i.rev), sum_moment hmax hm (profile_reflect hc hk),
      (Rate.profile hc hk).1.sum,Complex.ofReal_re] at h1
    have hk' : (k:ℝ) ≤ 43 := by exact_mod_cast (show k ≤ 43 by omega)
    have hD := (abs_le.mp (D_bound hc)).2
    unfold D at hD
    have hupper := mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ (k:ℝ)+1)
    linarith [hn i.rev]

def plain (a : ℝ) (i : Fin k) : Stopping.Ray where
  K := K (mass (vector k a)) i
  R := 0
  P := 1
  T := 0
  ξ := 0

lemma plain_good (hc : Crossing a μ) (hk : k = 42 ∨ k = 43) (i : Fin k) :
    Stopping.Good (plain a i) 1 := by
  constructor
  · exact ⟨zero_lt_one,le_rfl⟩
  · exact fun _ _ => le_rfl
  · intro v hv
    simpa only [Stopping.k,plain,Pi.zero_apply,mul_zero,sub_zero] using
      K_pos (profile_pos hc hk) i hv
  · exact fun _ _ => zero_lt_one
  · exact (rayEst hc hk i).int
  · exact aestronglyMeasurable_zero
  · simpa only [Stopping.k,plain,Pi.zero_apply,mul_zero,sub_zero] using
      A_int (profile_max hc hk) (profile_pos hc hk) i
  · exact le_rfl
  · simp [plain]

theorem expn_eq (A : Row k) (a : ℝ) (i : Fin k) (z : ℝ) :
    A.expn a i z = Stopping.exponent (plain a i) (plain a i.rev) 1 1 (A.x i) A.h z := by
  simp [Row.expn,Stopping.exponent,Stopping.k,Stopping.ell,plain,ray]

end WeightedHilbert.Bearing.Scalar
