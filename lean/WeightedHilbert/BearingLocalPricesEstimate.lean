import WeightedHilbert.BearingLocalPricesCost

/-!
# A weighted estimate for arbitrary widths

Apply the entropy inequality to nearest-first visits. The individual
stopping costs and an integrable majorant for the passing costs are
summed before integration. No comparison of the widths to the site
separations is used.
-/
noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace WeightedHilbert.Bearing.Band.Local

namespace Pricing
open Real
variable {ι : Type} [Fintype ι] {x d : ι → ℝ}

def budget (x d : ι → ℝ) (i : ι) : ℝ :=
  1/d i + 4 * ∑ j, d j / |x j-x i|^2

def majorant (x d : ι → ℝ) (i : ι) (z : ℝ) : ℝ :=
  Stopping.F (visit (x i) (d i) z) / (z-x i)^2 +
    ∑ j, (4/|x j-x i|^2) * visit (x j) (d j) z

lemma charge_bound (x d : ι → ℝ) (i : ι) (z : ℝ) :
    Stopping.charge univ (fun j => |z-x j|) (fun j => visit (x j) (d j) z) i /
      (z-x i)^2 ≤ majorant x d i z := by
  rw [Stopping.charge,majorant,add_div,sum_div]
  exact add_le_add le_rfl (sum_le_sum fun j _ => pass_bound (x i) (x j) (d j) z)

lemma majorant_integral (x : ι → ℝ) (hd : ∀ i, 0 < d i) (i : ι) :
    Integrable (majorant x d i) ∧
    (∫ z, majorant x d i z) = 2*π * budget x d i := by
  obtain ⟨hi,he⟩ := stop_integral (x i) (hd i)
  have hp (j : ι) (_ : j ∈ univ) :
      Integrable (fun z => (4/|x j-x i|^2) * visit (x j) (d j) z) :=
    (visit_integral (x j) (hd j)).1.const_mul _
  refine ⟨hi.add (integrable_finset_sum univ hp),?_⟩
  unfold majorant budget
  rw [integral_add hi (integrable_finset_sum univ hp),he,integral_finset_sum _ hp,
    mul_add,mul_sum,mul_sum]
  refine congrArg₂ (· + ·) (by ring) (sum_congr rfl ?_)
  intro j _
  rw [integral_const_mul,(visit_integral (x j) (hd j)).2]
  ring

lemma entropy_bound (hx : Function.Injective x) (hd : ∀ i, 0 < d i)
    {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) :
    ∀ᵐ z : ℝ, entropy x m 0 z ≤ ∑ i, m i * majorant x d i z := by
  have h := Stopping.stopping_subprobability hx (fun i => visit (x i) (d i))
    (fun i _ hz => visit_pos (hd i) hz)
  filter_upwards [h] with z hz
  refine (Stopping.schur_pointwise x m _ hm z hz).trans ?_
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (charge_bound x d i z) (hm i)

theorem arbitrary_widths (hx : Function.Injective x) (hd : ∀ i, 0 < d i) (u : ι → ℂ) :
    |H x u| ≤ ∑ i, mass u i * budget x d i := by
  refine (abs_H_le_energy phaseIdentity phaseMaximum hx u).trans ?_
  have he := entropy_integrable phaseIdentity phaseMaximum hx (mass_nonneg u) (le_refl 0)
  have h (i : ι) (_ : i ∈ univ) :
      Integrable (fun z => mass u i * majorant x d i z) :=
    (majorant_integral x hd i).1.const_mul _
  rw [energy,div_le_iff₀ (by positivity : (0:ℝ) < 2*π)]
  refine (integral_mono_ae he (integrable_finset_sum univ h)
    (entropy_bound hx hd (mass_nonneg u))).trans_eq ?_
  rw [integral_finset_sum univ h,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,(majorant_integral x hd i).2]
  ring

end Pricing

end WeightedHilbert.Bearing.Band.Local
