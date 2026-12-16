import WeightedHilbert.BearingProbability
/-!
# Adding the entropy losses

The difference between the actual and proposed logarithms is integrable
against the mass at a site. The bound for their remainders is obtained
before integration. In particular the two infinite integrals of the
unweighted pole and the total density never have to be separated.
-/
noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace WeightedHilbert.Bearing
open Profile

variable {n : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {s : Finset (Block b)} {a μ : ℝ}

lemma Selected.lower_mass (hs : Selected x b u s) (hb : ∀ i, 0 < b i)
    {B : Block b} (hB : B ∈ s) (i : Fin B.len) :
    weightB u B * b (B.site i) ≤ 1000 * mass u (B.site i) := by
  have hu := hs.lower B hB i
  change weightB u B ≤ 1000 * (mass u (B.site i)/b (B.site i)) at hu
  rwa [← mul_div_assoc,le_div_iff₀ (hb _)] at hu

lemma Selected.mass_pos (hs : Selected x b u s) (hb : ∀ i, 0 < b i)
    {B : Block b} (hB : B ∈ s) (i : Fin B.len) : 0 < mass u (B.site i) := by
  linarith only [hs.lower_mass hb hB i,mul_pos (hs.positive B hB) (hb (B.site i))]

lemma Selected.nonzero (hs : Selected x b u s) (hb : ∀ i, 0 < b i)
    {B : Block b} (hB : B ∈ s) (i : Fin B.len) : u (B.site i) ≠ 0 := by
  intro hu
  have h := hs.mass_pos hb hB i
  simp [mass,hu] at h

def delta (x : Fin n → ℝ) (u : Fin n → ℂ) (i : Fin n) (P : ℝ → ℝ) (z : ℝ) :=
  error (x i) (mass u i) (logPart x u 0 i) P z +
  mass u i * (siteLog x u 0 i z - P z/(z-x i)^2)

private lemma log_ineq {d S : ℝ} (hd : 0 < d) (hs : d ≤ S) (p : ℝ) :
    d * remainder (Real.log (S/d) - p) + d * (Real.log (S/d) - p) ≤
      S * Real.exp (-p) - d := by
  unfold remainder
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (min_le_right _ _) hd.le) le_rfl).trans_eq ?_
  rw [Real.exp_sub,Real.exp_log (div_pos (hd.trans_le hs) hd),
    Real.exp_neg]
  field_simp
  ring

theorem delta_le {z : ℝ} {i : Fin n} (hx : z ≠ x i) (hm : 0 < mass u i) (P : ℝ → ℝ) :
    delta x u i P z ≤ density x (mass u) z * Real.exp (-P z) - pole x (mass u) i z := by
  have hd : 0 < pole x (mass u) i z := div_pos hm (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))
  have hs : pole x (mass u) i z ≤ density x (mass u) z :=
    single_le_sum (f := fun j => pole x (mass u) j z)
      (fun j _ => div_nonneg (mass_nonneg u j) (sq_nonneg _)) (mem_univ i)
  refine le_trans (le_of_eq ?_) (log_ineq hd hs (P z))
  simp only [delta,error,siteLog,logPart,zero_pow (by decide : 2 ≠ 0),zero_add,pole]
  ring

lemma delta_integral (hx : StrictMono x) (hmax : IsPhaseMax x 0 u)
    {i : Fin n} (hu : u i ≠ 0) {P : ℝ → ℝ} (hP : Paid (x i) P) :
    Integrable (delta x u i P) ∧
    (∫ z, delta x u i P z) = cost (x i) (mass u i) (logPart x u 0 i) P +
      2*Real.pi*(mass u i * (cauchy x u 0 (x i) / u i).re) - mass u i * price (x i) P := by
  have hl := siteLaw x hx.injective u 0 le_rfl hmax i hu
  have hf : Paid (x i) (logPart x u 0 i) := hl.1
  have he := error_integrable (mass_nonneg u i) hf hP
  unfold Paid at hP
  have hi := (hl.1.sub hP).const_mul (mass u i)
  simp only [Pi.sub_apply] at hi
  refine ⟨he.add hi,?_⟩
  unfold delta price cost
  rw [integral_add he hi,integral_const_mul,integral_sub hl.1 hP,hl.2]
  ring

lemma delta_sum (hc : Crossing a μ) (hx : StrictMono x)
    (hb : ∀ i, 0 < b i) (hs : Selected x b u s) :
    ∀ᵐ z : ℝ, (∑ B ∈ s, ∑ i, delta x u (B.site i) (bill x s B a i) z) ≤ 0 := by
  filter_upwards [bill_probability hc hx hb s,Phase.ae_off x] with z hq hz
  have hi := sum_le_sum (s := s) fun B hB =>
    sum_le_sum (s := univ) fun i _ => delta_le (hz _) (hs.mass_pos hb hB i) (bill x s B a i)
  simp_rw [sum_sub_distrib,← mul_sum] at hi
  rw [retained_sum hb hs (fun i => pole x (mass u) i z) (by
    intro i h; simp [pole,mass,h])] at hi
  exact hi.trans (sub_nonpos.mpr (mul_le_of_le_one_right
    (density_nonneg x (mass_nonneg u) z) hq))

end WeightedHilbert.Bearing
